#!/usr/bin/env python3
"""Rebuild only generated native artifacts in an owned Mochi checkout with one CC."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import time


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('spec', type=Path)
    p.add_argument('manifest', type=Path)
    p.add_argument('--cc', type=Path, required=True)
    p.add_argument('--source', required=True)
    p.add_argument('--targets', nargs='+', default=['mochi', 'mochid'])
    a = p.parse_args()
    spec, manifest, cc = a.spec.resolve(), a.manifest.resolve(), a.cc.resolve()
    assert spec.name=='spec' and (spec/'Mochi').is_dir()
    assert 'package mochi' in (spec/'lakefile.lean').read_text()
    assert not manifest.exists(), 'use a new manifest path; retain old evidence'
    build = spec/'.lake/build'
    assert not build.is_symlink()
    env = dict(os.environ, LEAN_NUM_THREADS='6', CC=str(cc), PYTHONDONTWRITEBYTECODE='1')
    env.pop('LEAN_CC',None)
    for k in ('MOCHI_TOKEN','MOCHI_REMOTE','MOCHID_FOOTPRINT','MOCHI_AUTO_UPGRADE','MOCHI_LEANFACTS'):
        env.pop(k,None)
    prefix=Path(subprocess.check_output(['lake','env','lean','--print-prefix'],
                                       cwd=spec,env=env,text=True).strip())
    leanc=prefix/'bin/leanc'
    # Lake also uses LEAN_CC to link. Keep the toolchain driver, which adds its
    # runtime library paths, while fixing the underlying native compiler.
    driver=manifest.with_suffix('.cc')
    driver.write_text('#!/bin/sh\nexport LEAN_CC='+shlex.quote(str(cc))+'\nexec '
                      +shlex.quote(str(leanc))+' "$@"\n')
    driver.chmod(0o755)
    env['LEAN_CC']=str(driver)
    removed = []
    for f in list(build.rglob('*')):
        if f.is_file() and f.name.endswith(('.o','.o.export','.a','.so','.bc')):
            for q in (f, f.with_name(f.name+'.trace'), f.with_name(f.name+'.hash')):
                if q.exists():
                    removed.append(str(q.relative_to(build)))
                    q.unlink()
    for target in a.targets:
        for suffix in ('','.trace','.hash'):
            q=build/'bin'/(target+suffix)
            if q.exists():
                removed.append(str(q.relative_to(build)))
                q.unlink()
    data={'source':a.source,'spec':str(spec),'compiler':str(cc),
          'compiler_version':subprocess.check_output([str(cc),'--version'],env=env,text=True).splitlines()[0],
          'compiler_sha256':sha(cc),'native_outputs_removed':len(removed),
          'driver_sha256':sha(driver),'leanc_sha256':sha(leanc),
          'native_cache_disabled':True,'kernel_objects_retained':True,
          'flags_sha256':{k:hashlib.sha256(env.get(k,'').encode()).hexdigest()
                          for k in ('CFLAGS','CPPFLAGS','LDFLAGS','NIX_CFLAGS_COMPILE','NIX_LDFLAGS')},
          'targets':a.targets}
    manifest.write_text(json.dumps(data,indent=2)+'\n')
    start=time.monotonic()
    with manifest.with_suffix('.log').open('wb') as log:
        r=subprocess.run(['nice','lake','--no-cache','build',*a.targets],cwd=spec,env=env,
                         stdout=log,stderr=subprocess.STDOUT)
    data['seconds']=time.monotonic()-start
    data['exit']=r.returncode
    manifest.write_text(json.dumps(data,indent=2)+'\n')
    if r.returncode:
        raise SystemExit(r.returncode)
    objects=[f for f in build.rglob('*') if f.is_file() and f.name.endswith(('.o','.o.export'))]
    producers=set()
    for start in range(0,len(objects),100):
        text=subprocess.check_output(['readelf','-p','.comment',*[str(f) for f in objects[start:start+100]]],
                                     text=True,stderr=subprocess.DEVNULL)
        for line in text.splitlines():
            if ']  ' in line:
                producers.add(line.split(']  ',1)[1])
    data['native_objects']=len(objects)
    data['object_producers']=sorted(producers)
    assert producers and all('GCC:' in x for x in producers), producers
    data['binary_sha256']={t:sha(build/'bin'/t) for t in a.targets}
    manifest.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data),flush=True)


if __name__=='__main__':
    main()
