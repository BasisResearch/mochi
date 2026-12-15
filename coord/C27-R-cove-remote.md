# Cove clone over the internet

The client fetches one 47,937,789-byte reply without compression. It does not issue a request per file. Both the curl POST and the Caddy response matcher need to opt into compression. The API uses `application/octet-stream`, which [Caddy excludes from its default response matcher](https://caddyserver.com/docs/caddyfile/directives/encode). The change adds `--compressed` to the existing POST and explicitly retains the documented default response types plus the protocol type in one encoder.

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

After deployment, run from the MBP (OUT must be new):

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
