// usage: node run-node.mjs BUILD_DIR STACK_MB ARGS... : runs the MochiWasm benchmark
// main in a worker thread with a STACK_MB engine stack (0 = main thread, default stack)
import { Worker, isMainThread, workerData } from 'worker_threads';
import { createRequire } from 'module';
const require = createRequire(import.meta.url);
async function run(dir, args) {
  const MochiWasm = require(dir + '/mochi-node.js');
  const t0 = performance.now();
  const m = await MochiWasm();
  console.log(`instantiate\t${(performance.now() - t0).toFixed(1)} ms`);
  const code = m.callMain(args);
  const mu = process.memoryUsage();
  console.log(`exit ${code}\twasm memory ${(m.HEAPU8.length/1048576).toFixed(0)} MB\tnode rss ${(mu.rss/1048576).toFixed(0)} MB`);
}
if (isMainThread) {
  const [dir, stack, ...args] = process.argv.slice(2);
  if (+stack === 0) await run(dir, args);
  else new Worker(new URL(import.meta.url), { workerData: { dir, args }, resourceLimits: { stackSizeMb: +stack } });
} else await run(workerData.dir, workerData.args);
