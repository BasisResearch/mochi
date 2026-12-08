// Serve DIR on 127.0.0.1:PORT; each POST /result is appended to RESULTS (JSON lines).
// usage: node serve.mjs DIR PORT RESULTS
import http from 'http'; import fs from 'fs'; import path from 'path';
const [dir, port, results] = process.argv.slice(2);
const types = { '.html': 'text/html', '.js': 'text/javascript', '.wasm': 'application/wasm' };
http.createServer((req, res) => {
  if (process.env.LOG) console.error(req.method, req.url, req.headers['user-agent']?.slice(0, 40));
  if (req.method === 'POST' && req.url === '/result') {
    let b = ''; req.on('data', (c) => (b += c)); req.on('end', () => { fs.appendFileSync(results, b + '\n'); res.end('ok'); });
    return;
  }
  const f = path.join(dir, decodeURIComponent(new URL(req.url, 'http://x').pathname));
  if (!f.startsWith(dir) || !fs.existsSync(f) || fs.statSync(f).isDirectory()) { res.statusCode = 404; return res.end(); }
  res.setHeader('Content-Type', types[path.extname(f)] || 'application/octet-stream');
  fs.createReadStream(f).pipe(res);
}).listen(+port, '127.0.0.1');
