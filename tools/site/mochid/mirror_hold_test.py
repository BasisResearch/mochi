#!/usr/bin/env python3
"""Run the real installer and sync against private paths and command doubles."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

D = Path(__file__).resolve().parent

STUB = r'''import json,os,pathlib,subprocess,sys
r=pathlib.Path(os.environ['HOLD_CASE']); a=sys.argv[1:]; cmd=pathlib.Path(sys.argv[0]).name
if cmd=='install':
 keep=[]; i=0
 while i<len(a):
  if a[i] in ('-o','-g'): i+=2
  else: keep.append(a[i]); i+=1
 sys.exit(subprocess.call([os.environ['HOLD_REAL_INSTALL'],*keep]))
if cmd in ('id','chown','chgrp','runuser','caddy'): sys.exit(0)
if cmd=='systemctl':
 with (r/'calls').open('a') as f:f.write(json.dumps(a)+'\n')
 sys.exit(0)
if cmd=='mochid' and a[:2]==['projects','list']:
 for n,port,repo,branch in [('mochi',7878,'fixture/mochi','main'),('cove',7879,'fixture/cove','cove'),('kensa',7880,'-','main')]:
  store=r/('srv/mochi' if n=='mochi' else 'srv/projects/'+n)
  mirror=r/('srv/mochi-mirror' if n=='mochi' else 'srv/mirrors/'+n)
  print(n,port,store,mirror,repo,branch)
 sys.exit(0)
if cmd=='mochid' and a[:2]==['projects','check']:sys.exit(0)
if cmd=='mochid' and a[:2]==['projects','caddy']:print('# fixture caddy');sys.exit(0)
raise SystemExit('unexpected command: '+cmd+' '+repr(a))
'''


def executable(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


class Holds(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='mirror-hold-test-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.env = dict(os.environ, HOLD_CASE=str(self.root),
                        HOLD_REAL_INSTALL=shutil.which('install'))
        for key in ('MOCHI_MIRROR_HOLD_DIR', 'MOCHI_REMOTE', 'MOCHI_TOKEN'):
            self.env.pop(key, None)

    def install_fixture(self):
        r = self.root
        commands = r / 'commands'
        for name in ('install','id','chown','chgrp','runuser','systemctl','caddy'):
            executable(commands/name, '#!'+sys.executable+'\n'+STUB)
        self.env.update(PATH=str(commands)+os.pathsep+os.environ['PATH'],
                        MOCHI_STATEMENTS_LATER='1')
        src = r/'srv/mochid-src'
        tools = src/'tools/site/mochid'
        tools.mkdir(parents=True)
        for name in ('mochi','mochid','mogi'):
            executable(src/'spec/.lake/build/bin'/name, '#!'+sys.executable+'\n'+STUB)
        for name in ('mochi-after-land','mochi-github-sync','mochid-project','mochi-project-env',
                     'projects','mochid.service','mochid.socket','mochid@.service',
                     'mochid-project@.service','mochi-mirror@.path','mochi-mirror@.service',
                     'mochi-github-sync@.service','mochi-github-sync@.timer','Caddyfile'):
            shutil.copyfile(D/name, tools/name)
        executable(tools/'memory-max.sh', '#!/bin/sh\necho 17179869184\n')
        executable(src/'tools/box/install-fleet.sh', '#!/bin/sh\nexit 0\n')
        for name in ('srv/mochi/.mochi','srv/mochi-mirror/.git','srv/projects/cove/.mochi',
                     'srv/projects/kensa/.mochi','srv/mirrors/cove/.git','etc/systemd/system',
                     'etc/caddy','var/www/mochi','var/lib/mochi/.ssh'):
            (r/name).mkdir(parents=True, exist_ok=True)
        for name in ('etc/caddy/mochi-token','etc/caddy/Caddyfile',
                     'var/lib/mochi/.ssh/id_ed25519','var/lib/mochi/.ssh/mirror-cove'):
            (r/name).write_text('test fixture, not a credential\n')
        text = (D/'install.sh').read_text()
        # Relocate only the absolute install roots. Execute the real control flow.
        for prefix in ('/srv/','/etc/','/var/'):
            text = text.replace(prefix, str(r/prefix.strip('/'))+'/')
        script = r/'install.sh'
        script.write_text(text)
        return script

    def install_run(self, script):
        calls = self.root/'calls'
        calls.unlink(missing_ok=True)
        p = subprocess.run(['sh',script], env=self.env, capture_output=True, text=True)
        self.assertEqual(p.returncode,0,(p.stdout,p.stderr))
        return p, [json.loads(x) for x in calls.read_text().splitlines()]

    def check_install_hold(self, override=False, symlink=False):
        script = self.install_fixture()
        directory = self.root/('operator-holds' if override else 'etc/mochid/mirror-hold')
        directory.mkdir(parents=True)
        if override:
            self.env['MOCHI_MIRROR_HOLD_DIR']=str(directory)
        hold = directory/'cove'
        if symlink:
            hold.symlink_to('pending-decision')
        else:
            hold.write_text('keep held until the lead decides\n')
        for _ in range(2):
            p,calls = self.install_run(script)
            self.assertIn(['disable','--now','mochi-github-sync@cove.timer'],calls)
            self.assertNotIn(['enable','--now','mochi-github-sync@cove.timer'],calls)
            self.assertIn(['enable','--now','mochi-github-sync@mochi.timer'],calls)
            self.assertFalse(any(a[-1:] == ['mochi-github-sync@kensa.timer'] for a in calls))
            self.assertIn(['enable','--now','mochi-mirror@cove.path'],calls)
            self.assertIn(['enable','--now','mochid-project@cove.service'],calls)
            self.assertIn('GitHub mirror held by',p.stdout)
            self.assertTrue(hold.is_symlink() if symlink else hold.is_file())
        hold.unlink()
        _,calls = self.install_run(script)
        self.assertIn(['enable','--now','mochi-github-sync@cove.timer'],calls)

    def test_existing_mirrors(self):
        script = self.install_fixture()
        self.env["MOCHI_EXISTING_MIRRORS"] = "1"
        executable(self.root / "commands/runuser", "#!/bin/sh\nexit 33\n")
        executable(self.root / "commands/git", "#!/bin/sh\nexit 34\n")
        self.install_run(script)
        (self.root / "srv/mirrors/cove/.git").rmdir()
        p = subprocess.run(["sh",script], env=self.env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertIn("missing existing mirror", p.stderr)

    def test_deploy_preserves_hold_and_other_projects_and_release(self):
        self.check_install_hold()

    def test_dangling_hold_marker_is_still_a_hold(self):
        self.check_install_hold(symlink=True)

    def test_installer_uses_configured_hold_directory(self):
        self.check_install_hold(override=True)

    def test_held_sync_exits_before_snapshot_export_or_stamp(self):
        r=self.root
        hold=r/'holds'; hold.mkdir(); (hold/'cove').touch()
        stamps=r/'stamps'; stamps.mkdir(); stamp=stamps/'cove.at'; stamp.write_text('unchanged\n')
        envfile=r/'env.sh'
        envfile.write_text('project() { NAME=$1; REPO=fixture; STORE=/unused; MIRROR=/unused; BRANCH=cove; }\n'
                           'snapshot() { echo unexpected > "$HOLD_CASE/snapshot"; exit 99; }\n')
        env=dict(self.env, MOCHI_ENV=str(envfile),MOCHI_MIRROR_HOLD_DIR=str(hold),
                 MOCHI_MIRROR_STAMP_DIR=str(stamps))
        p=subprocess.run(['sh',D/'mochi-github-sync','cove'],env=env,capture_output=True,text=True)
        self.assertEqual(p.returncode,0,(p.stdout,p.stderr))
        self.assertIn('mirror held by',p.stderr)
        self.assertIn('nothing was pushed',p.stderr)
        self.assertFalse((r/'snapshot').exists())
        self.assertEqual(stamp.read_text(),'unchanged\n')


if __name__ == '__main__':
    unittest.main(verbosity=2)
