"""Start the candidate daemon on a private ephemeral port. Never use a live profile."""
import json
import os
from pathlib import Path
import secrets
import selectors
import shutil
import signal
import subprocess
import sys
import tempfile
from urllib.error import HTTPError
from store import Layer, Store
from test_store import A, B, DESC, FILES


def check(binary):
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        writer, reader = secrets.token_hex(32), secrets.token_hex(32)
        (root/'writer').write_text(writer)
        (root/'reader').write_text(reader)
        shutil.copyfile(Path(__file__).with_name('store.py'), root/'store.py')
        profile = root/'profile'
        profile.write_text(json.dumps(dict(database=str(root/'shared'), port=0,
                                           token=str(root/'writer'), reader=str(root/'reader'),
                                           budget=1 << 24)))
        with subprocess.Popen([binary, 'build-store'], cwd=d, start_new_session=True,
                              env=dict(os.environ, MOCHI_BUILD_PROFILE=str(profile)),
                              stdout=subprocess.PIPE, text=True) as proc:
            try:
                with selectors.DefaultSelector() as sel:
                    sel.register(proc.stdout, selectors.EVENT_READ)
                    assert sel.select(30), 'no sandbox port'
                url = 'http://127.0.0.1:'+str(int(proc.stdout.readline()))
                coordinator = Store(url, writer, Layer(root/'local1', 1 << 24))
                worker = Store(url, reader, Layer(root/'local2', 1 << 24))
                key = coordinator.publish(DESC, FILES, A)
                worker.index('test', B)
                assert worker.fetch(key, B) == FILES
                try:
                    worker.publish(DESC, FILES, B)
                except HTTPError as e:
                    assert e.code == 403
                else:
                    raise AssertionError('read-only worker published')
                print('sandbox authority and worker permissions passed')
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGTERM)


if __name__ == '__main__':
    check(str(Path(sys.argv[1]).resolve()))
