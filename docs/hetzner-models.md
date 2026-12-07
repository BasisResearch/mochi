# Local model on the Hetzner box (E1)

This doc records how Qwen4-35B-A3B is served on the Hetzner box with llama.cpp, and how opencode is pointed at it (c13-spec, "Models and harness"). It gives the exact steps and the throughput measured with 1, 3, 5 and 8 concurrent opencode sessions.

Box: `ssh hetzner-mochi` (root@2.29.250.90), Ubuntu 26.04.1, kernel 7.0.0-44. The CPU is an AMD Ryzen 9 7950X3D (16 cores / 32 threads, Zen 4, AVX-512 including VNNI and BF16). It has 125 GB RAM, no GPU, and a 1.8 TB RAID root. Everything runs on the host: no VMs, no containers.

## Summary

- **Model:** `ggml-org/Qwen4-35B-A3B-GGUF`, **Q8_0** (45.6 GiB, 55.5B params; 3 shards plus a Q8_0 MTP sidecar), Apache-2.0.
- **Architecture:** llama.cpp supports it natively as `qwen4exp`, including the per-layer n-gram ("PLE") hash embeddings (merged in PR #33626, 2026-12-03). The model has one PLE layer (`ple_layer_ids: [2]`), which matches the loader's one-PLE-layer limit. The 20B-entry n-gram table is IQ4_NL in these GGUFs and is lazy-loaded from disk (`--lazy-mode auto`), so it is not resident in RAM. No model swap was needed.
- **Server:** `llama-server` runs as the systemd unit `llama-server.service` on `127.0.0.1:8080`. It has 8 parallel slots × 131072 context tokens each, an OpenAI-compatible API, and model alias `qwen4-35b-a3b`.
- **Harness:** opencode 1.19.6 at `/usr/local/bin/opencode`, with provider `llama` and model `llama/qwen4-35b-a3b`.
- **Token accounting:** opencode records per-call token counts (input, output, cache read) in its SQLite store and in `opencode run --format json` events. They match llama-server's counts exactly (see "Token counts from opencode").
- **Throughput:** one stream decodes at about 9.6 tok/s. With 8 concurrent opencode sessions, each gets about 2.5 tok/s, about 12 tok/s in aggregate (CPU-bound). See "Throughput with concurrent opencode sessions".

## Why Q8_0

Memory is not the constraint:

- Only 10 of the 40 layers are full attention, with 2 KV heads × 256 head dim. At f16 that is 10 × 2 (K,V) × 2 × 256 × 2 B = **20 KiB per token**.
- So 8 slots × 131072 tokens is about 20 GiB of KV.
- The other 30 layers are linear attention (Gated DeltaNet), with a fixed-size state per slot.
- Q8_0 weights are 45.6 GiB, the n-gram table stays on disk, and KV is 20 GiB. That leaves about 55 GiB free.
- BF16 (about 111 GB) would not leave room.

Speed barely depends on the quantization, because the CPU is compute-bound here, not bandwidth-bound. `llama-bench`, 16 threads unless noted:

| quant | size | pp512 tok/s | tg64 tok/s |
|---|---|---|---|
| Q4_K_M | 30.6 GiB | 164 (175 @ 32 threads) | 10.9 (12.4 @ 8 threads) |
| Q8_0 | 45.6 GiB | 140 | 10.3 (10.8 @ 8 threads) |
| Q8_0, at depth 8192 | | 109 | 9.7 |

Q4_K_M is only about 13% faster, so we take the higher-fidelity Q8_0. Q4_K_M stays on disk in the same directory if we want to trade quality for speed.

## Steps

All steps run as root on the box.

### 1. Build llama.cpp

```sh
DEBIAN_FRONTEND=noninteractive apt-get install -y build-essential cmake ninja-build \
  libcurl4-openssl-dev libssl-dev python3-venv python3-pip jq curl sqlite3 python3-pytest
mkdir -p /opt/llama && cd /opt/llama
git clone https://github.com/ggml-org/llama.cpp src && cd src   # built at 56354d960 (2026-12-06), version 1.1.1-dev build 13041
cmake -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_NATIVE=ON -DLLAMA_CURL=ON -DLLAMA_BUILD_TESTS=OFF
cmake --build build -j32
```

`GGML_NATIVE=ON` compiles the CPU backend with `-march=native` (Zen 4 AVX-512 / VNNI / BF16). The build log shows `Adding CPU backend variant ggml-cpu: -march=native`. GCC 15.2, CMake 4.2.3.

### 2. Download the model

```sh
python3 -m venv /opt/llama/venv && /opt/llama/venv/bin/pip install -U "huggingface_hub[hf_xet]"
cd /opt/models
/opt/llama/venv/bin/hf download ggml-org/Qwen4-35B-A3B-GGUF \
  Qwen4-35B-A3B-Q8_0-00001-of-00003.gguf Qwen4-35B-A3B-Q8_0-00002-of-00003.gguf \
  Qwen4-35B-A3B-Q8_0-00003-of-00003.gguf mtp-Qwen4-35B-A3B-Q8_0.gguf \
  --local-dir /opt/models/qwen4-35b-a3b
# optional, for comparison:
/opt/llama/venv/bin/hf download ggml-org/Qwen4-35B-A3B-GGUF --include "Qwen4-35B-A3B-Q4_K_M-*" --local-dir /opt/models/qwen4-35b-a3b
```

Gotcha: `hf download --include A --include B` / `--include A B` silently honoured only the last pattern for us. Name the files explicitly. The download takes about 7 minutes for Q8_0.

We use ggml-org's conversion, which follows the llama.cpp PR. Small tensors are Q8_0, the hyper-connections BF16, and the PLE table IQ4_NL. A 2-shard Q8_0 from unsloth (about 59 GB) and bartowski quants also exist; we did not test them.

### 3. llama-server as a systemd service

```sh
useradd --system --home /opt/llama --shell /usr/sbin/nologin llama
chown -R llama:llama /opt/models
```

`/etc/default/llama-server`:

```sh
LLAMA_MODEL=/opt/models/qwen4-35b-a3b/Qwen4-35B-A3B-Q8_0-00001-of-00003.gguf
LLAMA_PARALLEL=8
# total context, split evenly across slots: 8 x 131072
LLAMA_CTX=1048576
LLAMA_THREADS=16
# -tb must equal -t: -t 16 -tb 32 makes every prompt ubatch cost ~11.7 s
LLAMA_THREADS_BATCH=16
```

`/etc/systemd/system/llama-server.service`:

```ini
[Unit]
Description=llama.cpp server (Qwen4-35B-A3B)
After=network-online.target
Wants=network-online.target

[Service]
Type=simple
User=llama
Group=llama
EnvironmentFile=/etc/default/llama-server
ExecStart=/opt/llama/src/build/bin/llama-server -m ${LLAMA_MODEL} --alias qwen4-35b-a3b --host 127.0.0.1 --port 8080 --parallel ${LLAMA_PARALLEL} -c ${LLAMA_CTX} -t ${LLAMA_THREADS} -tb ${LLAMA_THREADS_BATCH} --jinja --metrics --slots
Restart=on-failure
RestartSec=5
LimitMEMLOCK=infinity
LimitNOFILE=65536

[Install]
WantedBy=multi-user.target
```

```sh
systemctl daemon-reload && systemctl enable --now llama-server
curl -s 127.0.0.1:8080/health        # {"status":"ok"} after ~35 s of loading
journalctl -u llama-server -f        # per-request timings
curl -s 127.0.0.1:8080/metrics       # Prometheus counters (tokens_predicted_total, prompt_tokens_total, ...)
```

The server binds to localhost only. Caddy on the box does not proxy it.

**Thread pitfall (cost us a run).** With `-t 16 -tb 32`, every prompt micro-batch took about 11.7 s whatever its size: a 17-token tool-result prompt took 23 s, and a 7.3K-token system prompt prefilled at 31 tok/s. We isolated it with throwaway servers on another port:

| server flags | 10-token prompt |
|---|---|
| `-np 1 -c 16384 -t 16` | 0.44 s |
| `-np 1 -c 131072 -t 16` | 0.40 s |
| `-np 8 -c 1048576 -t 16` | 0.40 s |
| `-np 8 -c 1048576 -t 16 --kv-unified` | 0.39 s |
| `-np 1 -c 131072 -t 16 -tb 32` | **23.5 s** |
| `-np 8 -c 1048576 -t 16 -tb 32` | **23.5 s** |

So neither slot count nor context size matters, only the mismatched `-tb`. `llama-bench -t 32` alone is fine (pp512 175 tok/s). Keep `-t` and `-tb` equal. We did not dig into the ggml threadpool cause.

### 4. opencode

```sh
curl -fsSL https://opencode.ai/install -o /tmp/oc-install.sh && bash /tmp/oc-install.sh   # installs ~/.opencode/bin/opencode (1.19.6)
ln -sf ~/.opencode/bin/opencode /usr/local/bin/opencode
```

`~/.config/opencode/opencode.json`:

```json
{
  "$schema": "https://opencode.ai/config.json",
  "model": "llama/qwen4-35b-a3b",
  "small_model": "llama/qwen4-35b-a3b",
  "autoupdate": false,
  "share": "disabled",
  "provider": {
    "llama": {
      "npm": "@ai-sdk/openai-compatible",
      "name": "llama.cpp (local)",
      "options": { "baseURL": "http://127.0.0.1:8080/v1", "apiKey": "local" },
      "models": {
        "qwen4-35b-a3b": {
          "name": "Qwen4-35B-A3B Q8_0 (local)",
          "tool_call": true,
          "reasoning": true,
          "limit": { "context": 131072, "output": 16384 }
        }
      }
    }
  }
}
```

Non-interactive use: `opencode run --auto --format json --title <t> "<prompt>"` in the workspace directory. `--auto` approves tool permissions. The arm C git wrapper and PATH from c13-spec are not part of E1.

## Token counts from opencode

Each model call is one assistant message. Its token counts are available in two places.

1. **`opencode run --format json` stdout:** one JSON event per line. Every `{"type":"step_finish"}` event carries `part.tokens`:
   ```json
   {"total":7611,"input":153,"output":65,"reasoning":0,"cache":{"write":0,"read":7393}}
   ```
2. **The persistent store** `~/.local/share/opencode/opencode.db` (SQLite; `opencode db path`). This works without capturing stdout:
   ```sh
   sqlite3 ~/.local/share/opencode/opencode.db "
     select m.session_id, json_extract(m.data,'$.time.created'), json_extract(m.data,'$.time.completed'),
            json_extract(m.data,'$.tokens.input'), json_extract(m.data,'$.tokens.output'),
            json_extract(m.data,'$.tokens.cache.read')
     from message m join session s on s.id=m.session_id
     where s.directory=? and json_extract(m.data,'$.role')='assistant' order by m.time_created"
   ```
   - `session` has per-session totals (`tokens_input`, `tokens_output`, `tokens_reasoning`, `tokens_cache_read`, `tokens_cache_write`) plus `directory`, `title` and `model`.
   - `part` rows of type `step-finish` repeat the per-call tokens.

These match llama-server's own per-request log exactly. On the first test session, call 1 was `input 7326 / output 68`, and the server logged `prompt eval 7326 tokens`, `eval 68 tokens`. The `cache.read` field is llama.cpp's reused-prefix count from the slot's prompt cache.

Caveats for the parser:
- `reasoning` is always 0. llama.cpp returns thinking text as `reasoning_content`, and opencode stores it as `reasoning` parts, but the server's `usage.completion_tokens` already includes the thinking tokens. So `output` is output plus reasoning, and we cannot split them from the counts.
- `input` excludes cached tokens. The prompt size of a call is `input + cache.read`.
- `cost` is 0 (no pricing configured).

`tools/models/bench-report.py` has a working parser for the JSON events.

## Throughput with concurrent opencode sessions

Task: `/opt/bench/template`, a two-function Python module (`textstats.py`: `word_freq`, `top_k`) with stub bodies and a pytest file. Prompt: "Implement word_freq and top_k in textstats.py so that python3 -m pytest -q passes. Run the tests to confirm."
- Each session gets a fresh copy in `/opt/bench/work/n<N>-<i>`.
- `tools/models/bench-opencode.sh N` launches the N sessions at once and snapshots `/metrics` and the journal.
- `tools/models/bench-report.py` summarises the results.

Columns:
- **decode tok/s per stream:** the server's `eval time` rate per request, which is the generation speed one agent sees. Given token-weighted (Σtokens / Σtime), as the median, and as the 10th percentile.
- **aggregate decode tok/s:** the `/metrics` delta of `tokens_predicted_total` divided by the wall time of the whole batch.
- **prompt tok sent (oc):** Σ(`input` + `cache.read`) over opencode's calls, i.e. the full prompt of every call.
- **prompt tok computed (server):** the `/metrics` delta of `prompt_tokens_total`, the tokens actually prefilled.
- **out tok:** the sum of opencode's per-call `output` tokens (thinking included).

Results, 2026-12-07, Q8_0, `-np 8 -c 1048576 -t 16 -tb 16`:

| N | tests pass | wall s | session s (mean / max) | calls | out tok | decode tok/s per stream (weighted / median / p10) | aggregate decode tok/s | prompt tok sent (oc) | prompt tok computed (server) | aggregate prefill tok/s |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1/1 | 312 | 312 / 312 | 6 | 2278 | 9.59 / 9.64 / 9.30 | 7.30 | 53334 | 8214 | 26.3 |
| 3 | 3/3 | 286 | 273 / 286 | 17 | 1859 | 4.10 / 5.26 / 3.26 | 6.50 | 136003 | 17031 | 59.5 |
| 5 | 5/5 | 234 | 199 / 233 | 25 | 3007 | 3.69 / 4.01 / 2.44 | 12.87 | 198050 | 5425 | 23.2 |
| 8 | 8/8 | 506 | 363 / 506 | 43 | 6192 | 2.53 / 2.58 / 1.74 | 12.23 | 345331 | 8673 | 17.1 |

Raw data is on the box in `/opt/bench/results/n{1,3,5,8}/`: one opencode JSON event stream per session, `/metrics` snapshots and the server journal. Regenerate the table with `python3 /opt/bench/bench-report.py /opt/bench/results/n{1,3,5,8}`.

Reading it:
- **One stream decodes at about 9.6 tok/s.** With 8 sessions in flight, each stream gets about 2.5 tok/s. Aggregate decode saturates around 12–13 tok/s at N ≥ 5, so the CPU is the ceiling. Batching 8 MoE tokens touches up to 8× as many experts per layer, so a step costs nearly 8× as much compute.
- **Aggregate decode is total predicted tokens / wall time.** It includes prefill and tool-execution time, and the tail where only a few sessions are still running, so it understates the batched-step rate.
- **Prefill was nearly free here, which flatters the numbers.** opencode's system prompt (about 7.3K tokens) is the same for every session. The slots still held it from earlier runs, and llama-server picks a slot by longest-common-prefix (`selected slot by LCP similarity` in the journal), so each call prefilled only its new tokens: 345K tokens sent at N=8, 8.7K computed. Real C13 runs will use different repos and task prompts, so expect each new session to pay the shared prefix once per slot (7.3K tokens at about 130 tok/s ≈ 55 s if that slot's cache is cold) plus its task-specific context.
- **Output length varies run to run** (N=1 produced 2278 output tokens here vs 450 in the first test session) because the model's thinking varies. Session time is dominated by decode.
- **Rule of thumb for planning:** 8 concurrent agents get about 2.5 tok/s each, about 12 tok/s total, so roughly 1M output tokens per day for the box.

## Blockers and follow-ups

- **No blockers for E1.** The model, server, harness and token accounting all work, and every benchmark session solved the task.
- **The box limits C13 throughput (for Kiran).** About 12 tok/s aggregate decode means an 8-agent arm run moves at about 2.5 tok/s per agent, and a 5-call toy task took about 6 min at N=8. Real Lean tasks with long contexts will be slower. Options: accept it and size runs to it; use fewer slots per run for latency; use speculative decoding with the downloaded MTP sidecar (`mtp-Qwen4-35B-A3B-Q8_0.gguf`, not yet tested); or use a GPU box / hosted endpoint, which c13-spec already lists for Muse and Kimi.
- **Untested:** MTP speculative decoding, Q4_K_M under concurrent load, and prompt-cache behaviour with distinct per-session prompts.
