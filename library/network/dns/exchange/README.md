# Matched DNS replies

Match an A or AAAA reply against the exact question your client sent. This package checks the transaction ID, flags, and echoed question, then identifies the relevant addresses or a CNAME target. The transport must check the source endpoint before calling it. [Reply matching standard](https://www.rfc-editor.org/rfc/rfc5452.html#section-9.1)

## Contract guarantees

Address, alias, and truncation results prove that the reply carries the offered transaction ID and exactly one question, with the same QTYPE and QCLASS bytes as the query. The answer window starts at the end of that question, its kind equals the decoded QTYPE, and its class is IN. A returned alias carries the offered transaction ID. Address iteration advances within the answer window and returns the requested family. Use the returned window with the same immutable packet.

A follow-up question has a different transaction ID and is confined to the reported output prefix. Invalid input or an insufficient destination leaves the destination untouched. The provider detects repeated names within a reply and stops after eight aliases. [Public contract](dns_exchange.truss) · [Resolver policy](../resolver/README.md)

Open proof obligations include exact flag matching, case-insensitive name equality, compressed owner and alias provenance, and correspondence of decoded address words and TTLs to the selected record bytes. The transport supplies the source endpoint check. [Wire name parsing](../wire/README.md)
