# Cove clone over the internet

Compression is live since deploy1491, as confirmed by lead. Lead measured the upgraded Mac1491 production clone at6.35/6.37s (median6.36s), versus approximately14s before. The final section closes Cove with that real internet result; the remaining Mac/client-link phases are unmeasured.

Before1477, the client fetched one 47,937,789-byte reply without compression. It did not issue a request per file. Both the curl POST and the Caddy response matcher need to opt into compression. The API uses `application/octet-stream`, which [Caddy excludes from its default response matcher](https://caddyserver.com/docs/caddyfile/directives/encode). The change adds `--compressed` to the existing POST and explicitly retains the documented default response types plus the protocol type in one encoder.

## Actual remote-client arm

The 1471 client on aws-dev cloned public `https://mochi.kirancodes.me/cove`, over the internet, with approximately114msRTT. These are production reads only; all writes land in new private local directories.

| Arm | Full wall | curl wall | TCP/TLS/first byte | Wire bytes | Connections | Client CPU | Client peak |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| Actual internet, current1471 |4.02s|2.827s|0.115/0.232/0.369s|47,937,789|1|1.32s|375.2MiB|
| Actual internet, request compression alone |4.11s|2.870s|0.113/0.229/0.367s|47,937,789|1|1.39s|375.3MiB|
| Lead's MBP1471, about130msRTT |14s|unmeasured|unmeasured|unmeasured|unmeasured|unmeasured|unmeasured|

The extra MBP time cannot be assigned exactly from aws-dev. On this actual internet arm the bytes take2.46s after first byte and client processing about1.2s; repeated RTTs and a per-file HTTP loop are ruled out. A slower transfer or Mac processing remains to be distinguished on that machine. The portable probe below records both. No claim that a loopback measurement is the MBP measurement.

## Private-copy change, same head1475

Both arms use the same daemon and hosted Cove123-change/1295-file store behind real Caddy2.6.2 and the repository's route/config, with the receiving curl limited to4MiB/s. These are controlled transfer-limited copy tests, with no added latency; they are not the actual internet arm.

| Arm | End-to-end wall, two samples | Median | curl median | Wire bytes | Client peak |
| --- | --- | ---: | ---: | ---: | ---: |
| Prior head client/config |12.220,12.213s|12.217s|11.033s|47,937,789|371.7MiB|
| Compressed client/config |5.208,5.214s|5.211s|4.046s|18,449,494|373.9MiB|

57.3% less wall time and61.5% fewer wire bytes. Old clients still receive the uncompressed body on the new config and clone successfully (1.260s unshaped). Every resulting canonical objects/log file is byte-identical to the fixture. SHA256 objects `2424e85e1de0c50a8f371c7197bf6af809059f061381d3b3df6e12ee7c242e58`, log `45087faf061d9e8fb72effe4412c861d7aba35481ad13e32049cedf0049fedc5`.

All six other local everyday-command results stay in `C27-R-cove-everyday.md`; their loopback numbers are not WAN promises. Refresh-memory continues separately on `C27-R-cove-refresh-memory` after this cheap transport fix.

## Verification and deployment

There is no new Lean function or proof obligation: all verified Lean library source, theorem statements and Spec definitions are byte-for-byte unchanged from head1475. The existing unverified `httpPost` only changes its curl argument list by adding `--compressed`; it still passes the decoded body through all original reply/store checks. Exact-byte checks above cover the transport boundary. No new axiom, trusted entry, or admission change.

Build/default, no_sorry_text0, TCB94entries/117files, board, four ordinary and four hot integrations, real Caddy project routing and standard regression runner all PASS. Regression summary:7pass,1known expected (`C27-R-textgate-scope`),0unexpected failures. Both client upgrade and Caddy config reload are necessary; updating only the daemon or client does not enable wire compression. No production configuration was changed by this worker.

The portable Mac phase probe remains available (OUT must be new):

```
python3 tools/diag/c27-cove-remote/remote.py --client /path/to/mochi --out /tmp/cove-remote-after
```

It records full wall, TCP/TLS/first-byte/transfer time, wire bytes, CPU and peak memory. Compare with the14s observation, then attribute the remaining delta using the actual MBP phases. `bench.py` reproduces the controlled private-copy arm. Raw aggregate evidence is in `C27-R-cove-remote-evidence.json`.

## Exact Caddy patch for lead (1477)

Apply the following diff to **`/etc/caddy/Caddyfile`** on the box, inside the existing `mochi.kirancodes.me` site block. The repository source is `tools/site/mochid/Caddyfile`; `tools/site/mochid/install.sh` installs it at that absolute path. Replace the existing single `encode gzip` directive with this block; do not add a second encoder. The explicit matcher retains the existing default compressible types and adds `application/octet-stream*`, the binary MIME type used by Mochi replies. Project routing and authentication stay unchanged. This is the exact source diff landed in 1477, with paths relabeled to the installed file.

```diff
--- a/etc/caddy/Caddyfile
+++ b/etc/caddy/Caddyfile
@@ -1,5 +1,44 @@
 mochi.kirancodes.me {
-	encode gzip
+	# Caddy's default response types plus Mochi's binary protocol envelope.
+	# A single encoder retains negotiation for clients without Accept-Encoding.
+	encode gzip {
+		match {
+			header Content-Type application/octet-stream*
+			header Content-Type application/atom+xml*
+			header Content-Type application/eot*
+			header Content-Type application/font*
+			header Content-Type application/geo+json*
+			header Content-Type application/graphql+json*
+			header Content-Type application/javascript*
+			header Content-Type application/json*
+			header Content-Type application/ld+json*
+			header Content-Type application/manifest+json*
+			header Content-Type application/opentype*
+			header Content-Type application/otf*
+			header Content-Type application/rss+xml*
+			header Content-Type application/truetype*
+			header Content-Type application/ttf*
+			header Content-Type application/vnd.api+json*
+			header Content-Type application/vnd.ms-fontobject*
+			header Content-Type application/wasm*
+			header Content-Type application/x-httpd-cgi*
+			header Content-Type application/x-javascript*
+			header Content-Type application/x-opentype*
+			header Content-Type application/x-otf*
+			header Content-Type application/x-perl*
+			header Content-Type application/x-protobuf*
+			header Content-Type application/x-ttf*
+			header Content-Type application/xhtml+xml*
+			header Content-Type application/xml*
+			header Content-Type font/*
+			header Content-Type image/svg+xml*
+			header Content-Type image/vnd.microsoft.icon*
+			header Content-Type image/x-icon*
+			header Content-Type multipart/bag*
+			header Content-Type multipart/mixed*
+			header Content-Type text/*
+		}
+	}
 	# each project's API at /NAME/api/ and downloads at /NAME/dl/ (install.sh, `mochid projects caddy`)
 	import /etc/caddy/mochi-projects.caddy
 	handle /api/* {
```

Lead applies the patch and runs:

```sh
caddy validate --config /etc/caddy/Caddyfile --adapter caddyfile
systemctl reload caddy
```

Reload only after validation succeeds. The worker has not accessed or changed the box for this follow-up. The complete repository config was already validated and exercised with real Caddy 2.6.2 on a private two-project copy.

**Backward compatibility:** yes. Caddy negotiates gzip only when the request advertises support. A client from before 1477 does not request it, so its response remains uncompressed; no protocol version or decoding change is forced onto it. The old-client/new-config private-copy test passed in 1.260 s, with `gzip=false`, 47,937,789 wire bytes and the same objects/log SHA256 values listed above. Upgraded clients use curl `--compressed`, negotiate gzip and transparently decode the response before the existing integrity checks. Both sides are needed for the speedup; neither side requires a synchronized upgrade. The upgraded-client/new-config private-copy arm transferred 18,449,494 bytes instead of 47,937,789. The exact MBP post-reload WAN timing remains to be measured.

## After deploy 1491: aws-dev verification and original MBP access limitation

Lead confirms that deploy1491 at07:01ET installed `tools/site/mochid/Caddyfile` through `install.sh`, reloaded Caddy, and validated it. No manual box step was needed. Production responses now negotiate gzip for upgraded clients. This worker made no box configuration changes.

**At publication1506, direct MBP timing was unavailable.** `kirancodes@kirans-macbook-pro` resolves and responds, but refuses authentication with both existing aws-dev identities (the default identity and the configured operator identity). No agent is configured. No access settings were changed and no authentication loop was attempted. Default: supply the Mac probe below for lead to run, or use an authenticated MBP target supplied by lead; do not substitute aws-dev numbers for a Mac measurement.

The independent **aws-dev → public production Cove** arm uses the exact same upgraded client in both conditions (SHA256 `56f69ad5385405922e27cf212d556608c5ceae44e77e90acf62604f1ab029cfc`). Six alternating samples disable only curl's compression option for the control. Both arms use the live Caddy config. These are production reads into new private local directories.

| Condition | End-to-end wall, three samples | Median wall | Median curl | Wire bytes | Client peak, median |
| --- | --- | ---: | ---: | ---: | ---: |
| Same client, compression disabled |4.793,4.079,4.092s|4.092s|2.889s|47,937,789|373.7MiB|
| Same client, gzip requested |3.042,3.250,3.062s|3.062s|1.838s|18,449,494|373.4MiB|

Every sample has **one HTTP/2 POST, one connection, zero redirects**, with objects/log bytes identical to the canonical123-change/1295-file fixture. An additional old-client/new-live-config arm also succeeds with the original47,937,789-byte response. Compression reduces wire bytes61.5%; the same-client median wall improves25.2% on this link. The pre-compression MBP14s observation remains a different machine and link.

Ranked compressed-arm phases (medians of per-sample durations, so independently rounded phase medians need not sum to median wall):

| Phase | Median wall |
| --- | ---: |
| Transfer after first byte |1.490s|
| Outside curl: client startup, processing and local writes |1.225s|
| Request after TLS through first byte |0.121s|
| TLS handshake |0.116s|
| TCP connect |0.112s|
| DNS |0.001s|

TCP/TLS/request through first byte totals about0.35s. There is no repeated request or per-file round-trip term in the measured clone, so a round-trip rewrite is not justified by this evidence. Whether the MBP's remaining time is transfer, Mac processing or an upgrade request remains to be measured on that machine. Per-command protocol and Lean functions are unchanged by this follow-up.

The portable probe now counts **every** curl invocation and connection, records redirects and compression negotiation requests, and uses `%{stderr}` timing output compatible with macOS curl7.70+ (the prior `%output{...}` required8.3+). It starts the clone from its own fresh neutral output directory to avoid an inherited parent-store lock mark (separately recorded as `C27-R-clone-parent-lock`). It does not print request arguments, headers, credentials or bodies. Same-client `--no-compression` provides the control arm. All six same-client runs above exercised the updated probe from inside a Mochi workspace and succeeded.

On the MBP, use an upgraded client and this updated probe from the published source checkout. Upgrade the client separately, outside the timed command if needed. Run:

```sh
python3 tools/diag/c27-cove-remote/remote.py \
  --client "$(command -v mochi)" \
  --out "/tmp/cove-wan-after1491-$(date +%Y%m%d-%H%M%S)"
```

The printed report includes `wall_s`, `request_count`, `connection_count`, per-request curl phases, compression requested, client CPU/peak memory and canonical store hashes. `requested_compression` must be true and wire bytes should be18,449,494 for this fixture; an older client reports false and transfers47,937,789. Return the report to rank the actual MBP remainder before changing transport behavior. Repeat with a new output path for additional samples; add `--no-compression` for a same-client control. Raw public-arm reports and ranking are in `C27-R-cove-remote-post1491.json`.

Publication gates: native build and mandatory regression runner exit0 (7 passed,1 known expected `C27-R-textgate-scope`,0 failed); text gate0; TCB94 entries/119 files; all6 same-client live-read runs HTTP200,12 exact canonical-file comparisons with0 mismatches; board check. This publication changes only diagnostic/coordination files: no Lean theorem, Spec definition, protocol, TCB or production config change. Lead has since supplied the two Mac wall times in the final section; a Mac phase breakdown remains unavailable.

## Final MBP measurement and Cove closure

Lead ran `mochi clone https://mochi.kirancodes.me/cove` on the MBP with **Mac client1491 and live compression**: **6.35s and6.37s, median6.36s**, against approximately14s before compression. That is about55% less wall time. These are the actual Mac-to-production measurements supplied by lead, distinct from the worker's aws-dev internet measurements and the private-copy tests.

| Actual internet client | Post-compression full clone wall | Evidence |
| --- | ---: | --- |
| MBP, Mac client1491 |6.35/6.37s; median6.36s|Lead's two production-read runs|
| aws-dev, measured client SHA256 above |3.042/3.250/3.062s; median3.062s|Saved per-request phase logs and exact canonical-byte checks|

The MBP remains about3.30s slower than the aws-dev median. No client-side Mac phase log is available to separate **download, decode, writes and checks**, or count that client's requests. Lead also measured0.38s time to first byte **on the forge page**. That is a different endpoint and is not used as the clone API's first-byte time or subtracted from clone wall time. The Linux one-request trace cannot identify where the Mac's extra time goes.

The portable request-counting probe is available in `tools/diag/c27-cove-remote/remote.py` if Mac phase evidence becomes available later. No additional transport or verified-function change is selected from the wall-time difference alone. Per lead's instruction to close if the remainder cannot be attributed, **Cove is done**: all seven measured everyday commands are below5s on the private local copy; the measured MBP internet clone is6.36s. This does not claim a sub5s WAN result. The independent shell-lock issue remains on its own board item.

`C27-R-cove-remote-post1491.json` records the supplied Mac samples and explicitly marks its missing phase/count/byte/memory data. This closure changes only the reports and our board items. No box access, production Cove writes, Lean source, theorem statement, Spec definition, TCB entry or admission change.

Closure publication gates at freshbase1507: documentation/board only (4coordfiles); all906Lean sources byte-identical to clean1506, no statement/spec/function/axiom change. Native build and mandatory regression exit0:7passed,1knownexpectedC27-R-textgate-scope,0failed; no_sorry_text0; TCB94entries119files; board checkPASS. No new runtime/performance claim beyond lead-supplied Mac wall times.
