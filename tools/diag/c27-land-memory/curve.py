#!/usr/bin/env python3
"""Build deterministic private import/edit requests from a captured native request."""
import argparse, hashlib, json
from pathlib import Path

def enc(n):
 out=bytearray()
 while n>=128: out.append((n%128)+128); n//=128
 out.append(n); return bytes(out)
def text(s): return enc(len(s))+b''.join(enc(ord(c)) for c in s)
def path(p): return enc(len(p))+b''.join(text(s) for s in p)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('request',type=Path);ap.add_argument('out',type=Path);a=ap.parse_args()
 data=a.request.read_bytes();pos=0
 def nat():
  nonlocal pos
  n=sh=0
  while True:
   b=data[pos];pos+=1;n|=(b&127)<<sh
   if b<128:return n
   sh+=7
 def string(): return ''.join(chr(nat()) for _ in range(nat()))
 def blob():
  nonlocal pos
  n=nat();b=data[pos:pos+n];pos+=n;return b
 assert nat()==3 and nat()==0 and nat()==2
 string()
 if nat(): string()
 string()
 for _ in range(nat()):
  for _ in range(nat()): string()
 assert nat()==1
 header=data[:pos];fs=[]
 for _ in range(nat()):
  p=[string() for _ in range(nat())];b=blob()
  if p[0]!='c27-land-memory': fs.append((p,b))
 suffix=data[pos:]
 a.out.mkdir(parents=True,exist_ok=False)
 info=[]
 for kind in ['import','edit']:
  for n in [100,500,1223,3000]:
   if kind=='import':
    new=[(['c27-land-memory',f'file-{i}.txt'],b''.join((f'private import file {i} row {j}: '+'x'*100+'\n').encode() for j in range(100))) for i in range(n)]
    target=fs+new
   else:
    if n>len(fs):continue
    target=[(p,b+(b'\nprivate refactor memory probe\n' if i<n else b'')) for i,(p,b) in enumerate(fs)]
   raw=header+enc(len(target))+b''.join(path(p)+enc(len(b))+b for p,b in target)+suffix
   fn=f'{kind}-{n}.request.bin';(a.out/fn).write_bytes(raw)
   info.append(dict(file=fn,kind=kind,changed_files=n,total_files=len(target),content_bytes=sum(len(b) for p,b in target),new_content_bytes=sum(len(b) for p,b in target)-sum(len(b) for p,b in fs),request_bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest()))
 (a.out/'manifest.json').write_text(json.dumps(info,indent=2)+'\n')
 print(json.dumps(info,indent=2))
if __name__=='__main__':main()
