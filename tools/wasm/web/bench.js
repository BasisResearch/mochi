// Browser benchmark for the wasm read side (docs/wasm-spike.md). Runs in a
// page or a worker; `mode` is "full" (objects + log) or "ck" (checkpoint + log).
const QUERIES = ['forge\tchanges', 'forge\tfiles', 'forge\tconflicts', 'forge\tbundle',
  'forge\tblame\tspec/Main.lean', 'search\tdefs\tMochi.Forge.Fast.serveC', 'search\tsorries'];

async function bench(mode, base) {
  const r = { mode, where: typeof window === 'undefined' ? 'worker' : 'main', ua: navigator.userAgent, steps: [] };
  const step = (what, t0, extra = {}) => r.steps.push({ what, ms: +(performance.now() - t0).toFixed(1), ...extra });
  try {
    let t = performance.now();
    const get = async (f) => new Uint8Array(await (await fetch(base + f)).arrayBuffer());
    const [objs, log, ck] = await Promise.all([mode === 'full' ? get('objects') : new Uint8Array(0), get('log'),
      mode === 'ck' ? get('head.ck') : new Uint8Array(0)]);
    step('fetch', t, { bytes: objs.length + log.length + ck.length });
    t = performance.now();
    const m = await MochiWasm({ locateFile: (p) => base + p });
    step('instantiate', t);
    t = performance.now();
    if (m._mochi_js_init() !== 0) throw new Error('init failed');
    step('lean init', t);
    const put = (a) => { const p = m._malloc(Math.max(1, a.length)); m.HEAPU8.set(a, p); return p; };
    const out = () => m.HEAPU8.slice(m._mochi_js_out(), m._mochi_js_out() + m._mochi_js_out_len());
    t = performance.now();
    const pc = put(ck), po = put(objs), pl = put(log);
    const rc = m._mochi_js_load(pc, ck.length, po, objs.length, pl, log.length);
    m._free(pc); m._free(po); m._free(pl);
    if (rc !== 0) throw new Error('load: ' + new TextDecoder().decode(out()));
    step('load', t, { heapMB: m.HEAPU8.length >> 20 });
    t = performance.now();
    if (m._mochi_js_index() !== 0) throw new Error('index failed');
    step('index (srcOfF, ownerIx)', t, { heapMB: m.HEAPU8.length >> 20 });
    r.outputs = {};
    for (const q of QUERIES) {
      t = performance.now();
      const n = m.lengthBytesUTF8(q) + 1, p = m._malloc(n);
      m.stringToUTF8(q, p, n);
      m._mochi_js_query(p); m._free(p);
      const o = out();
      step('q ' + q.replaceAll('\t', ' '), t, { bytes: o.length, heapMB: m.HEAPU8.length >> 20 });
      r.outputs[q] = await sha256(o);
    }
    r.heapMB = m.HEAPU8.length >> 20;
  } catch (e) { r.error = String(e && e.stack || e); }
  return r;
}

async function sha256(b) {
  const h = new Uint8Array(await crypto.subtle.digest('SHA-256', b));
  return Array.from(h, (x) => x.toString(16).padStart(2, '0')).join('');
}

if (typeof window === 'undefined') {
  // worker
  onmessage = async (e) => { importScripts(e.data.base + 'mochi-web.js'); postMessage(await bench(e.data.mode, e.data.base)); };
}
