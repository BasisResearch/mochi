Full Cove comparison at landed1610 (gated1607 binary).

Mapped parent: **2,018,876 → 911,700 kB**, below976,562 by64,862kB. Loaded peak6,435,988kB. U: **20.167s mapped / 24.924s loaded (0.809x)**.

**9164 checks;2 differences, both forge-search deadline refusal;0 independent wrong-byte differences.** Original64:62fixed,2recurring searchcapdifferences. All19fromfull1440arefixed. Loaded51/51expected; mapped50/51. Stores/workspaces match; actual snapshotU and fullpull preserved.

Whole harness: mapped600.279s / loaded408.354s (1.470x). Keep loaded default. Search deadline and slower rows remain explicit; no cap was increased.

Original19: resolve/result; resolve/out; resolve/err; conflicts-resolved/result; conflicts-resolved/out; conflicts-resolved/err; pull-full/result; pull-full/out; headck/result; headck/out; headck-stream/result; headck-stream/out; histories-path/result; histories-path/out; file-at/result; file-at/out; fix/.mochi/base; store/objects; store/log

|Request|Kind|Client|Loaded s|Mapped s|Ratio|Mapped expected|Parent HWM kB|
|---|---|---|---:|---:|---:|---|---:|
|api|http:usage|current|0.002|0.004|2.000|True|747968|
|workspace-new|agent:wsNew|current|9.032|6.776|0.750|True|747968|
|status-before-legacy|agent:status|legacy-f782|3.224|6.381|1.979|True|747968|
|status-before-compact|agent:status|current|0.114|0.114|1.000|True|747968|
|workspace-stale|agent:wsNew|current|8.331|5.080|0.610|True|747968|
|land-1|agent:land|current|7.130|7.178|1.007|True|747968|
|status-after-1-legacy|agent:status|legacy-f782|3.520|8.630|2.452|True|747968|
|status-after-1-compact|agent:status|current|1.968|0.916|0.465|True|747968|
|land-2|agent:land|legacy-f782|8.532|10.090|1.183|True|747968|
|status-after-2-legacy|agent:status|legacy-f782|3.871|8.680|2.242|True|747968|
|status-after-2-compact|agent:status|current|1.817|0.865|0.476|True|747968|
|workspace-after|agent:wsNew|current|8.582|7.534|0.878|True|747968|
|workspace-after-legacy|agent:wsNew|legacy-f782|4.723|5.931|1.256|True|761796|
|refresh-local|agent:refresh|current|19.669|59.458|3.023|True|761796|
|conflicts-clean|agent:conflicts|current|13.448|16.797|1.249|True|761796|
|obligations|agent:obligations|current|6.979|0.815|0.117|True|761796|
|claim-unknown|agent:claim|current|3.170|0.866|0.273|True|761796|
|release-unknown|agent:release|current|1.718|0.815|0.474|True|761796|
|search-blame|search|current|4.373|2.218|0.507|True|761796|
|forge-changes|forge:changes|current|0.685|2.017|2.945|True|761796|
|forge-files|forge:files|current|1.808|0.554|0.306|True|761796|
|forge-conflicts|forge:conflicts|current|0.024|2.178|90.750|True|761796|
|forge-blame|forge:blame|current|0.444|6.232|14.036|True|761796|
|forge-bundle|forge:bundle|current|6.471|14.057|2.172|True|794268|
|forge-tree|forge:tree|current|0.012|0.561|46.750|True|794268|
|forge-history|forge:history|current|0.010|2.547|254.700|True|794268|
|forge-change|forge:change|current|0.009|0.527|58.556|True|794268|
|forge-search|forge:search|current|0.799|30.001|37.548|False|794268|
|forge-histories|forge:histories|current|0.492|3.560|7.236|True|794268|
|forge-raw|forge:raw|current|0.004|0.546|136.500|True|794268|
|forge-raws|forge:raws|current|4.844|4.055|0.837|True|813200|
|cli-log|http:cli-log|current|0.164|0.064|0.390|True|813200|
|cli-show-change|http:cli-show-change|current|0.215|0.616|2.865|True|813200|
|cli-show-file|http:cli-show-file|current|0.114|0.615|5.395|True|813200|
|workspace-left|agent:wsNew|current|9.939|5.274|0.531|True|813200|
|workspace-right|agent:wsNew|current|9.798|4.873|0.497|True|813200|
|land-left|agent:land|current|9.290|6.430|0.692|True|813200|
|land-right-conflict|agent:land|current|20.263|39.151|1.932|True|813200|
|conflicts-open|agent:conflicts|current|13.289|25.424|1.913|True|813200|
|workspace-untouched|agent:wsNew|current|28.772|61.807|2.148|True|813200|
|land-untouched|agent:land|current|24.924|20.167|0.809|True|821724|
|workspace-fix|agent:wsNew|current|12.993|8.982|0.691|True|838152|
|resolve|agent:resolve|current|30.830|91.354|2.963|True|911700|
|conflicts-resolved|agent:conflicts|current|13.092|29.348|2.242|True|911700|
|workspace-rm|agent:wsRm|current|6.117|11.941|1.952|True|911700|
|pull-full|pull|current|3.114|0.152|0.049|True|911700|
|headck|http:headck|current|2.614|10.451|3.998|True|911700|
|headck-stream|http:headck-stream|current|0.251|6.559|26.131|True|911700|
|histories-path|http:histories-path|current|1.147|2.539|2.214|True|911700|
|file-at|http:file-at|current|1.939|1.934|0.997|True|911700|
|unknown-route|http:refusal|current|0.001|0.001|1.000|True|911700|

Memory fixes already landed: native packed plan replies and incremental stamps1501; historical-basis child and streamed exactpull1538; flat-row references plus compressed immutable key metadata1584; four-way integration1610. `PackedKeys.prepare_store_eq`, `FlatPacketRefs.produce_eq`, `PullRanges.reply_eq` retain the old results. Existing store/read/cache invariants and IO/fork contracts remain; standard axioms only, no new trusted interface. Full gates: coord/C27-R-fourway-resolve-1607.json.

The original fixture hashes did not change. The only metadata normalization is decoding and validating the private loopback URL; every remaining byte is compared.
