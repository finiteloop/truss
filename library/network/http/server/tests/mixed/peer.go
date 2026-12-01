package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"time"
)

type result struct {
	status   int
	protocol string
	body     []byte
}

func request(ctx context.Context, client *http.Client, method, url string, body []byte) (result, error) {
	req, err := http.NewRequestWithContext(ctx, method, url, bytes.NewReader(body))
	if err != nil {
		return result{}, err
	}
	resp, err := client.Do(req)
	if err != nil {
		return result{}, err
	}
	defer resp.Body.Close()
	content, err := io.ReadAll(resp.Body)
	if err != nil {
		return result{}, err
	}
	if resp.TLS == nil || resp.Header.Get("X-Mixed") != "yes" {
		return result{}, fmt.Errorf("%s %s did not receive the shared handler reply", method, url)
	}
	return result{resp.StatusCode, resp.TLS.NegotiatedProtocol, content}, nil
}

func expect(ctx context.Context, client *http.Client, method, url, protocol string, body, want []byte) error {
	got, err := request(ctx, client, method, url, body)
	if err != nil {
		return err
	}
	if got.status != 200 || got.protocol != protocol || !bytes.Equal(got.body, want) {
		return fmt.Errorf("%s %s returned status %d, ALPN %q, and %d body bytes", method, url, got.status, got.protocol, len(got.body))
	}
	return nil
}

func httpClient(config *tls.Config, h2 bool) *http.Client {
	protocols := new(http.Protocols)
	protocols.SetHTTP1(true)
	protocols.SetHTTP2(h2)
	if !h2 {
		config.NextProtos = []string{"http/1.1"}
	}
	return &http.Client{
		Transport: &http.Transport{TLSClientConfig: config, Protocols: protocols, MaxConnsPerHost: 1},
		Timeout:   8 * time.Second,
	}
}

func withoutALPN(ctx context.Context, config *tls.Config, address string) error {
	dialer := &tls.Dialer{NetDialer: &net.Dialer{}, Config: config}
	conn, err := dialer.DialContext(ctx, "tcp", address)
	if err != nil {
		return err
	}
	defer conn.Close()
	if err := conn.SetDeadline(time.Now().Add(5 * time.Second)); err != nil {
		return err
	}
	if selected := conn.(*tls.Conn).ConnectionState().NegotiatedProtocol; selected != "" {
		return fmt.Errorf("expected an absent ALPN result, got %q", selected)
	}
	requests := "POST /echo HTTP/1.1\r\nHost: fixture.local\r\nTransfer-Encoding: chunked\r\n\r\n" +
		"3\r\na\x00b\r\n0\r\n\r\n" +
		"GET / HTTP/1.1\r\nHost: fixture.local\r\nConnection: close\r\n\r\n"
	if _, err := io.WriteString(conn, requests); err != nil {
		return err
	}
	reader := bufio.NewReader(conn)
	for _, exchange := range []struct{ method, body string }{
		{http.MethodPost, "a\x00b"}, {http.MethodGet, "mixed"},
	} {
		resp, err := http.ReadResponse(reader, &http.Request{Method: exchange.method})
		if err != nil {
			return fmt.Errorf("read pipelined %s response head: %w", exchange.method, err)
		}
		body, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		if err != nil {
			return fmt.Errorf("read pipelined %s response body: %w", exchange.method, err)
		}
		if resp.StatusCode != 200 || string(body) != exchange.body {
			return fmt.Errorf("pipelined %s without ALPN returned %d %q", exchange.method, resp.StatusCode, body)
		}
	}
	return nil
}

type h2Frame struct {
	kind, flags byte
	stream      uint32
	payload     []byte
}

func writeH2Frame(conn net.Conn, frame h2Frame) error {
	length := len(frame.payload)
	header := []byte{byte(length >> 16), byte(length >> 8), byte(length), frame.kind, frame.flags, 0, 0, 0, 0}
	binary.BigEndian.PutUint32(header[5:9], frame.stream)
	_, err := conn.Write(append(header, frame.payload...))
	return err
}

func readH2Frame(conn net.Conn) (h2Frame, error) {
	for {
		var header [9]byte
		if _, err := io.ReadFull(conn, header[:]); err != nil {
			return h2Frame{}, err
		}
		length := int(header[0])<<16 | int(header[1])<<8 | int(header[2])
		if length > 16384 {
			return h2Frame{}, fmt.Errorf("HTTP/2 frame payload is %d bytes", length)
		}
		frame := h2Frame{kind: header[3], flags: header[4], stream: binary.BigEndian.Uint32(header[5:9]), payload: make([]byte, length)}
		if _, err := io.ReadFull(conn, frame.payload); err != nil {
			return h2Frame{}, err
		}
		switch frame.kind {
		case 4: // SETTINGS
			if frame.flags&1 == 0 {
				if err := writeH2Frame(conn, h2Frame{kind: 4, flags: 1}); err != nil {
					return h2Frame{}, err
				}
			}
		case 8: // WINDOW_UPDATE
		default:
			return frame, nil
		}
	}
}

func h2ExpectHead(expectation string) []byte {
	// Indexed POST and https, followed by short uncompressed HPACK literals.
	block := []byte{0x83, 0x87}
	for _, field := range [][2]string{
		{":path", "/echo"}, {":authority", "fixture.local"}, {"content-length", "3"}, {"expect", expectation},
	} {
		block = append(block, 0, byte(len(field[0])))
		block = append(block, field[0]...)
		block = append(block, byte(len(field[1])))
		block = append(block, field[1]...)
	}
	return block
}

func readH2Status(conn net.Conn, stream uint32, endStream bool, status string) error {
	frame, err := readH2Frame(conn)
	if err != nil {
		return fmt.Errorf("read HTTP/2 status %s: %w", status, err)
	}
	if frame.kind != 1 || frame.stream != stream || frame.flags&4 == 0 || (frame.flags&1 != 0) != endStream ||
		!bytes.HasPrefix(frame.payload, []byte("\x10\x07:status\x03"+status)) {
		return fmt.Errorf("want HTTP/2 status %s on stream %d, got frame type %d with flags %d on stream %d", status, stream, frame.kind, frame.flags, frame.stream)
	}
	return nil
}

func h2ExpectAndGoaway(ctx context.Context, config *tls.Config, address string) error {
	config.NextProtos = []string{"h2"}
	dialer := &tls.Dialer{Config: config}
	conn, err := dialer.DialContext(ctx, "tcp", address)
	if err != nil {
		return err
	}
	defer conn.Close()
	if err := conn.SetDeadline(time.Now().Add(5 * time.Second)); err != nil {
		return err
	}
	if protocol := conn.(*tls.Conn).ConnectionState().NegotiatedProtocol; protocol != "h2" {
		return fmt.Errorf("expected h2 ALPN, got %q", protocol)
	}
	if _, err := io.WriteString(conn, "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"); err != nil {
		return err
	}
	if err := writeH2Frame(conn, h2Frame{kind: 4}); err != nil { // SETTINGS
		return err
	}
	if err := writeH2Frame(conn, h2Frame{kind: 1, flags: 4, stream: 1, payload: h2ExpectHead("100-continue, other")}); err != nil {
		return err
	}
	if err := readH2Status(conn, 1, true, "417"); err != nil {
		return err
	}
	if err := writeH2Frame(conn, h2Frame{kind: 1, flags: 4, stream: 3, payload: h2ExpectHead("100-Continue, ,100-continue")}); err != nil {
		return err
	}
	if err := readH2Status(conn, 3, false, "100"); err != nil {
		return err
	}
	// Graceful shutdown leaves the open client-initiated request alive.
	if err := writeH2Frame(conn, h2Frame{kind: 7, payload: make([]byte, 8)}); err != nil {
		return err
	}
	body := []byte{97, 0, 98}
	if err := writeH2Frame(conn, h2Frame{kind: 0, flags: 1, stream: 3, payload: body}); err != nil {
		return err
	}
	if err := readH2Status(conn, 3, false, "200"); err != nil {
		return err
	}
	data, err := readH2Frame(conn)
	if err != nil {
		return err
	}
	if data.kind != 0 || data.stream != 3 || data.flags&1 == 0 || !bytes.Equal(data.payload, body) {
		return fmt.Errorf("HTTP/2 exchange did not finish after peer GOAWAY: %+v", data)
	}
	shutdown, err := readH2Frame(conn)
	if err != nil {
		return err
	}
	if shutdown.kind != 7 || shutdown.stream != 0 || len(shutdown.payload) < 8 ||
		binary.BigEndian.Uint32(shutdown.payload[:4]) != 3 || binary.BigEndian.Uint32(shutdown.payload[4:8]) != 0 {
		return fmt.Errorf("unexpected HTTP/2 shutdown response: %+v", shutdown)
	}
	return nil
}

func pending(ctx context.Context, client *http.Client, base, protocol string, status int) error {
	for attempt := 0; attempt < 20; attempt++ {
		got, err := request(ctx, client, http.MethodGet, base+"/pending", nil)
		if err != nil {
			return err
		}
		if got.protocol != protocol {
			return fmt.Errorf("pending exchange used %q", got.protocol)
		}
		if got.status == status {
			return nil
		}
		time.Sleep(15 * time.Millisecond)
	}
	return fmt.Errorf("pending exchange did not reach status %d", status)
}

func exercise(ctx context.Context, roots *x509.CertPool, address string) error {
	config := &tls.Config{RootCAs: roots, ServerName: "fixture.local", MinVersion: tls.VersionTLS13}
	if err := withoutALPN(ctx, config.Clone(), address); err != nil {
		return fmt.Errorf("absent ALPN: %w", err)
	}
	if err := h2ExpectAndGoaway(ctx, config.Clone(), address); err != nil {
		return fmt.Errorf("HTTP/2 expectations and peer shutdown: %w", err)
	}
	h1, h2 := httpClient(config.Clone(), false), httpClient(config.Clone(), true)
	defer h1.CloseIdleConnections()
	defer h2.CloseIdleConnections()
	base := "https://" + address
	if err := expect(ctx, h2, http.MethodGet, base+"/", "h2", nil, []byte("mixed")); err != nil {
		return fmt.Errorf("establish HTTP/2 connection: %w", err)
	}
	held := make(chan error, 1)
	go func() { held <- expect(ctx, h2, http.MethodGet, base+"/hold", "h2", nil, []byte("held")) }()
	if err := pending(ctx, h2, base, "h2", 200); err != nil {
		return fmt.Errorf("wait for held exchange: %w", err)
	}
	if err := expect(ctx, h1, http.MethodGet, base+"/", "http/1.1", nil, []byte("mixed")); err != nil {
		return err
	}
	body := bytes.Repeat([]byte{0, 97, 255}, 6500)
	if err := expect(ctx, h2, http.MethodPost, base+"/echo", "h2", body, body); err != nil {
		return err
	}
	if err := expect(ctx, h1, http.MethodPost, base+"/echo", "http/1.1", body, body); err != nil {
		return err
	}
	if err := expect(ctx, h2, http.MethodHead, base+"/", "h2", nil, nil); err != nil {
		return err
	}
	if err := expect(ctx, h1, http.MethodHead, base+"/", "http/1.1", nil, nil); err != nil {
		return err
	}
	if err := expect(ctx, h2, http.MethodGet, base+"/release", "h2", nil, []byte("released")); err != nil {
		return err
	}
	if err := <-held; err != nil {
		return err
	}
	cancelled, cancel := context.WithCancel(ctx)
	defer cancel()
	cancelResult := make(chan error, 1)
	go func() {
		_, err := request(cancelled, h2, http.MethodGet, base+"/hold", nil)
		cancelResult <- err
	}()
	if err := pending(ctx, h2, base, "h2", 200); err != nil {
		return fmt.Errorf("wait for cancellable exchange: %w", err)
	}
	cancel()
	if err := <-cancelResult; err == nil {
		return fmt.Errorf("cancelled HTTP/2 stream received a response")
	}
	// Go can try opening a second HTTP/2 connection while it waits for the
	// reset's PING acknowledgement. The other peer observes the cancellation
	// without racing that connection acquisition against the listener limit.
	if err := pending(ctx, h1, base, "http/1.1", 404); err != nil {
		return fmt.Errorf("wait for cancellation: %w", err)
	}
	return expect(ctx, h1, http.MethodGet, base+"/stop", "http/1.1", nil, []byte("done"))
}

func run(server, certificate, key, root string) error {
	rootPEM, err := os.ReadFile(root)
	if err != nil {
		return err
	}
	roots := x509.NewCertPool()
	if !roots.AppendCertsFromPEM(rootPEM) {
		return fmt.Errorf("read fixture trust root %s", root)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 45*time.Second)
	defer cancel()
	command := exec.CommandContext(ctx, server, certificate, key)
	command.Stderr = os.Stderr
	stdout, err := command.StdoutPipe()
	if err != nil {
		return err
	}
	if err := command.Start(); err != nil {
		return err
	}
	port, err := bufio.NewReader(stdout).ReadString('\n')
	if err != nil {
		command.Process.Kill()
		return fmt.Errorf("read server port: %w (%v)", err, command.Wait())
	}
	if err := exercise(ctx, roots, "127.0.0.1:"+port[:len(port)-1]); err != nil {
		command.Process.Kill()
		command.Wait()
		return err
	}
	return command.Wait()
}

func main() {
	if len(os.Args) != 5 {
		fmt.Fprintln(os.Stderr, "usage: mixed-peer SERVER CERTIFICATE PRIVATE_KEY TRUST_ROOT")
		os.Exit(2)
	}
	if err := run(os.Args[1], os.Args[2], os.Args[3], os.Args[4]); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
