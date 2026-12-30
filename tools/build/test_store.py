import concurrent.futures
import http.client
import tempfile
import threading
import unittest
import urllib.error
from pathlib import Path
from store import Layer, Store, encode, canonical, identity, sha, server

TOKEN = 'test'*10
DESC = dict(module='P', config='test')
FILES = {'lib/lean/P.olean': b'compiled', 'ir/P.setup.json': b'{"name":"P"}',
         'lib/lean/P.trace': b'{"depHash":"abcd","outputs":{"o":["abcd.olean"]}}',
         'lib/lean/P.olean.hash': b'abcd', 'ir/P.c': b'c', 'ir/P.c.hash': b'1',
         'lib/lean/P.ilean': b'i', 'lib/lean/P.ilean.hash': b'2'}
A, B = sha(b'A'), sha(b'B')


class StoreTest(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.shared = Layer(Path(root.name)/'authority', 1)
        self.srv = server(self.shared, TOKEN, 0)
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()
        self.addCleanup(self.srv.server_close)
        self.addCleanup(self.srv.shutdown)
        self.url = 'http://127.0.0.1:%d' % self.srv.server_port
        self.client, self.other = [Store(self.url, TOKEN, Layer(Path(root.name)/p, 1))
                                  for p in ['first', 'second']]

    def test_concurrent_gc(self):
        def publish(owner):
            return self.client.publish(DESC, FILES, owner)
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            self.assertEqual(set(pool.map(publish, [A, B]*5)), {identity(DESC)})
        self.client.release(A)
        self.other.index('test', B)
        self.assertEqual(self.other.fetch(identity(DESC), B), FILES)
        self.other.release(B)
        self.assertEqual(self.client.index('test', A), [])

    def test_warm_burst(self):
        key = self.client.publish(DESC, FILES, A)
        expected = self.client.records[key][1].encode()
        self.assertGreaterEqual(self.srv.request_queue_size, 32)

        def hit(i):
            self.assertEqual(self.client.rpc('pin', dict(key=key, owner=B)), expected)

        with concurrent.futures.ThreadPoolExecutor(32) as pool:
            list(pool.map(hit, range(1024)))
        self.client.release(A)
        self.other.index('test', B)
        self.assertEqual(self.other.fetch(key, B), FILES)

    def test_corruption(self):
        key = self.client.publish(DESC, FILES, A)
        self.other.index('test', B)
        with self.client.local.open() as db:
            db.execute("UPDATE entries SET payload=x'00'")
        self.assertEqual(self.client.fetch(key, A), FILES)
        with self.shared.open() as db:
            db.execute("UPDATE entries SET payload=x'00'")
        with self.assertRaises(urllib.error.HTTPError):
            self.other.fetch(key, B)
        self.assertEqual(self.client.publish(DESC, FILES, A), key)
        self.assertEqual(self.other.fetch(key, B), FILES)
        with self.assertRaises(urllib.error.HTTPError):
            self.client.publish(DESC, {**FILES, 'lib/lean/P.olean': b'other'}, B)

    def test_retain(self):
        first = self.client.publish(DESC, FILES, A+B)
        second = self.client.publish(dict(DESC, source='edited'), FILES, A+B)
        self.client.publish(DESC, FILES, B+A)
        self.client.release(A+B, keep=[second])
        self.assertEqual(len(self.other.index('test', A)), 2)
        self.other.release(B)
        self.assertEqual([r[0] for r in self.client.index('test', A)], [second])
        self.client.release(A)
        self.assertFalse(self.client.index('test', A))

    def test_invalid(self):
        payload = encode(FILES)
        for value in [encode({p:b for p,b in FILES.items() if not p.endswith('.ilean')}),
                      encode({**FILES, 'lib/lean/P.olean.hash': b'bad'}), payload[:-4], payload+b'x', encode({'lib/lean/P.olean': b'a'}),
                      encode({**FILES, 'ir/P.../escape': b'x'}), payload[::-1]]:
            with self.assertRaises(urllib.error.HTTPError):
                self.client.rpc('publish', dict(owner=A, descriptor=DESC, digest=sha(value)), value)
        with self.assertRaises(urllib.error.HTTPError):
            self.client.rpc('publish', dict(owner=A, descriptor=DESC, digest=sha(b'')), payload)
        # A disconnected sender never reaches the transaction.
        h = http.client.HTTPConnection('127.0.0.1', self.srv.server_port, timeout=3)
        data = canonical(dict(owner=A, descriptor=DESC, digest=sha(payload)))+b'\n'+payload
        h.request('POST', '/publish', data[:-2], {'Content-Length': str(len(data)),
                                                 'Authorization': 'Bearer '+TOKEN})
        h.sock.shutdown(1)
        self.assertEqual(h.getresponse().status, 400)
        h.close()
        self.assertEqual(self.client.index('test', A), [])
        self.client.token = 'forged'
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.client.publish(DESC, FILES, A)
        self.assertEqual(e.exception.code, 403)


if __name__ == '__main__':
    unittest.main()
