# Upload negotiation

Run in a scratch copy with `java -cp "$JAR" tlc2.TLC -config Upload.cfg Upload`.
TLC 52a6ba2 checked 693 distinct states from 128 initial states.

One request may see different servers at discovery and submission. The GET
of the project identity can advertise `Mochi-Upload: mz1`. Only an eligible
client with that answer sends a frame. Its bytes are 00 4D 5A 01, a little
endian uint32 raw length and one zlib stream. The old request parser requires
04 and rejects 00. Neither a refusal nor loss of a reply causes a resend.

NoUpgradeReplay, Once, Negotiated, Safe and Success check submission count, capability,
authorization, both limits, complete validation and the meaning of success.
Finishes assumes weak fairness of progress including timeout or loss.
The model ends at delivery to the ordinary request decoder. It assumes
lossless compression and abstracts the stream checks as valid. It does
not model publication. See tools/remote/upload_test.py for byte-level tests.

With Marker = 255, NoUpgradeReplay fails. Legacy servers echo the version
byte. A high marker can trigger the existing auto-upgrade and rerun hook.
Zero is older than protocol 4, so the refusal cannot trigger that hook.
