// Exercise the Truss HTTPS client against Go's independent HTTP and TLS stack.
package main

import (
	"bytes"
	"crypto/tls"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"time"
)

func bufferedResponse(w http.ResponseWriter, r *http.Request) {
	if r.Method == http.MethodGet {
		_, _ = w.Write([]byte{'a', 0})
		w.(http.Flusher).Flush()
		_, _ = w.Write([]byte("bcd"))
	}
}

func checkBuffered(client, roots, port string, wire int, scenarios ...string) error {
	for _, scenario := range scenarios {
		call := exec.Command(client, roots, port, strconv.Itoa(wire), scenario)
		if output, err := call.CombinedOutput(); err != nil || len(output) != 0 {
			return fmt.Errorf("buffered %s over HTTP/%d: %v (%q)", scenario, wire, err, output)
		}
	}
	return nil
}

func check(client, buffered, directory, profile string, expectedProto int) error {
	var zeros = bytes.Repeat([]byte{0, 1, 2, 3}, 24*1024)
	var observed = make(chan string, 4)
	server := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/buffered" {
			bufferedResponse(w, r)
			return
		}
		alpn := ""
		if r.TLS != nil {
			alpn = r.TLS.NegotiatedProtocol
		}
		observed <- fmt.Sprintf("%d %s %s %s %s", r.ProtoMajor, alpn, r.Method, r.Host, r.URL.RequestURI())
		w.Header().Add("X-Test", "first")
		w.Header().Add("X-Test", "second")
		if r.URL.Path == "/missing" {
			w.WriteHeader(http.StatusNotFound)
			_, _ = w.Write([]byte("missing"))
			return
		}
		w.Header().Set("Content-Length", strconv.Itoa(len(zeros)))
		if r.Method == http.MethodGet {
			_, _ = w.Write(zeros)
		}
	}))
	server.EnableHTTP2 = expectedProto == 2
	certificate, err := tls.LoadX509KeyPair(directory+"/localhost.pem", directory+"/localhost.key")
	if err != nil {
		return err
	}
	server.TLS = &tls.Config{Certificates: []tls.Certificate{certificate}}
	switch profile {
	case "dual":
		server.TLS.NextProtos = []string{"h2", "http/1.1"}
	case "h1":
		server.TLS.NextProtos = []string{"http/1.1"}
	case "absent":
		server.TLS.NextProtos = []string{}
	}
	server.StartTLS()
	defer server.Close()
	_, port, err := net.SplitHostPort(server.Listener.Addr().String())
	if err != nil {
		return err
	}
	roots := directory + "/root.pem"
	for _, method := range []string{"get", "head"} {
		req := exec.Command(client, "--tls", "--ca-file", roots, method, "127.0.0.1", port, "/exchange?q=1", "service.example", "3000")
		var stderr bytes.Buffer
		req.Stderr = &stderr
		output, err := req.Output()
		if err != nil {
			return fmt.Errorf("%s %s: %w (%s)", profile, method, err, stderr.String())
		}
		wantALPN := ""
		switch profile {
		case "h2", "dual":
			wantALPN = "h2"
		case "h1":
			wantALPN = "http/1.1"
		}
		expected := fmt.Sprintf("%d %s %s service.example /exchange?q=1", expectedProto, wantALPN, strings.ToUpper(method))
		select {
		case actual := <-observed:
			if actual != expected {
				return fmt.Errorf("%s wire request %q, want %q", profile, actual, expected)
			}
		default:
			return fmt.Errorf("%s request never reached handler", profile)
		}
		if method == "get" && !bytes.Equal(output, zeros) {
			return fmt.Errorf("%s GET published %d bytes, want %d exact bytes", profile, len(output), len(zeros))
		}
		if method == "head" {
			text := strings.ToLower(string(output))
			prefix := "http/1.1 200 "
			if expectedProto == 2 {
				prefix = "http/2 200\r\n"
			}
			if !strings.HasPrefix(text, prefix) || !strings.HasSuffix(text, "\r\n\r\n") ||
				!strings.Contains(text, "\r\nx-test: first\r\nx-test: second\r\n") {
				return fmt.Errorf("%s HEAD metadata %q", profile, text)
			}
		}
	}
	missing := exec.Command(client, "--tls", "--ca-file", roots, "get", "127.0.0.1", port, "/missing", "service.example", "3000")
	output, err := missing.Output()
	exit, failed := err.(*exec.ExitError)
	if !failed || exit.ExitCode() != 9 || string(output) != "missing" {
		return fmt.Errorf("%s error response body %q and status %v", profile, output, err)
	}
	if buffered != "" {
		return checkBuffered(buffered, roots, port, expectedProto, "get", "head", "body-short", "head-short", "missing")
	}
	return nil
}

func checkCleartextBuffered(client string) error {
	server := httptest.NewServer(http.HandlerFunc(bufferedResponse))
	defer server.Close()
	_, port, err := net.SplitHostPort(server.Listener.Addr().String())
	if err != nil {
		return err
	}
	return checkBuffered(client, "-", port, 1, "get", "head", "body-short", "head-short", "work-short")
}

func readFrame(stream io.Reader, kind, flags byte, id uint32) error {
	var header [9]byte
	if _, err := io.ReadFull(stream, header[:]); err != nil {
		return err
	}
	if header[3] != kind || header[4] != flags || binary.BigEndian.Uint32(header[5:]) != id {
		return fmt.Errorf("unexpected client frame %x", header)
	}
	length := int(header[0])<<16 | int(header[1])<<8 | int(header[2])
	_, err := io.CopyN(io.Discard, stream, int64(length))
	return err
}

func checkSettingsGate(client, directory string) error {
	cert, err := tls.LoadX509KeyPair(directory+"/localhost.pem", directory+"/localhost.key")
	if err != nil {
		return err
	}
	listener, err := tls.Listen("tcp4", "127.0.0.1:0", &tls.Config{
		Certificates: []tls.Certificate{cert}, NextProtos: []string{"h2"},
	})
	if err != nil {
		return err
	}
	defer listener.Close()
	done := make(chan error, 1)
	go func() {
		done <- func() error {
			stream, err := listener.Accept()
			if err != nil {
				return err
			}
			defer stream.Close()
			if err := stream.SetDeadline(time.Now().Add(5 * time.Second)); err != nil {
				return err
			}
			var preface [24]byte
			if _, err := io.ReadFull(stream, preface[:]); err != nil {
				return err
			}
			if string(preface[:]) != "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" {
				return fmt.Errorf("unexpected connection preface %q", preface)
			}
			if err := readFrame(stream, 4, 0, 0); err != nil {
				return err
			}
			settings := []byte{0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0}
			for _, count := range []byte{0, 1} {
				settings[14] = count
				if _, err := stream.Write(settings); err != nil {
					return err
				}
				if err := readFrame(stream, 4, 1, 0); err != nil {
					return err
				}
			}
			if err := readFrame(stream, 1, 5, 1); err != nil {
				return err
			}
			_, err = stream.Write([]byte{0, 0, 1, 1, 5, 0, 0, 0, 1, 136})
			return err
		}()
	}()
	_, port, err := net.SplitHostPort(listener.Addr().String())
	if err != nil {
		return err
	}
	req := exec.Command(client, "--tls", "--ca-file", directory+"/root.pem",
		"get", "127.0.0.1", port, "/gate", "service.example", "3000")
	output, err := req.CombinedOutput()
	if err != nil {
		return fmt.Errorf("initial zero stream limit: %w (%q)", err, output)
	}
	if len(output) != 0 {
		return fmt.Errorf("initial zero stream limit returned body %q", output)
	}
	return <-done
}

func main() {
	if len(os.Args) < 3 || len(os.Args) > 4 {
		fmt.Fprintln(os.Stderr, "usage: go run peer.go HTTP_CLIENT CERTIFICATE_DIRECTORY [BUFFERED_CLIENT_FIXTURE]")
		os.Exit(2)
	}
	client, directory := os.Args[1], os.Args[2]
	buffered := ""
	if len(os.Args) == 4 {
		buffered = os.Args[3]
	}
	for _, profile := range []struct {
		name string
		wire int
	}{{"h2", 2}, {"dual", 2}, {"h1", 1}, {"absent", 1}} {
		if err := check(client, buffered, directory, profile.name, profile.wire); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
	if err := checkSettingsGate(client, directory); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if buffered != "" {
		if err := checkCleartextBuffered(buffered); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
	fmt.Println("HTTP client automatic TLS protocol selection against Go passed")
}
