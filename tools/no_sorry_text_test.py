#!/usr/bin/env python3
"""Differential conformance to the named script, including Unicode boundaries.
Run after `cd spec && lake build Mochi.Search.NoSorryText`.
"""
from pathlib import Path
import argparse
import importlib.util, io, json, os, random, re, subprocess, unicodedata
parser=argparse.ArgumentParser()
parser.add_argument('--reference',type=Path)
args=parser.parse_args()
root=Path(__file__).resolve().parents[1]
reference_path=args.reference or root/'tools/no_sorry_text.py'
spec=importlib.util.spec_from_file_location('reference',reference_path)
ref=importlib.util.module_from_spec(spec);spec.loader.exec_module(ref)

def rule(s):
 for line in ref.code_only(s).split('\n'):
  m=ref.TOK.search(line)
  if m and (m.group(1)!='admit' or re.match(r'\s*admit\s*$',line)): return True
 return False

def read_text(s):
 return io.TextIOWrapper(io.BytesIO(s.encode('utf8')),encoding='utf8',errors='replace',newline=None).read()

fixed=['','sorry','admit','native_decide','all_goals sorry','by admit','admit d.L','by admit sorry',
 'theorem t : True := by\n  trivial\n  all_goals sorry\n','-- sorry\rall_goals native_decide',
 '/- sorry /- native_decide -/ admit -/','sor\"x\"ry',"sor'a'ry",'sor/--/ry','sor/- -/ry',
 'A.sorry','sorry.x',"sorry'",'sorry!','native_decide?','sorryAx','xsorry',' αsorry','🐈sorry',
 '𐐀sorry','₊sorry','¹sorry','α\u0301sorry','\"escape \\\" sorry\"','\"multiline\nsorry\"\nsorry',
 '\u0085admit\u00a0','  admit  ','\r\r\nadmit','-- comment\rsorry',"'\"' sorry", "'\\\\' sorry"]
chunks=['sorry','admit','native_decide','sorryAx',"sorry'",'A.sorry','by ','all_goals ','def ',
 '/-','-/','--','\n','\r','\r\n','\"','\\','\t',' ',"'",'a','x','_','.','!','?',':=',';',
 'α','ℕ','₁','₊','¹','🐈','𐐀','\u0301','\u00a0','\u0085','()','[]']
rng=random.Random(0xc27)
cases=fixed+[''.join(rng.choices(chunks,k=rng.randrange(1,36))) for _ in range(20000)]
# Test both boundaries around every Unicode class interval endpoint.
src=(root/'spec/Mochi/Search/ScriptChars.lean').read_text()
word_section=src.split('def wordRanges',1)[1].split('def spaceRanges',1)[0]
space_section=src.split('def spaceRanges',1)[1].split('def inRanges',1)[0]
for section,kind in [(word_section,'word'),(space_section,'space')]:
 ranges=[tuple(map(int,m)) for m in re.findall(r'\((\d+), (\d+)\)',section)]
 actual=bytearray(0x110000)
 for lo,hi in ranges:actual[lo:hi+1]=b'\1'*(hi-lo+1)
 pat=re.compile(r'\w' if kind=='word' else r'\s')
 for n,value in enumerate(actual):
  if bool(value)!=bool(pat.fullmatch(chr(n))):raise AssertionError((kind,n))
 for lo,hi in ranges:
  for n in {lo-1,lo,hi,hi+1}:
   if 0<=n<0x110000 and not 0xd800<=n<=0xdfff:
    c=chr(n)
    cases += [c+'sorry','sorry'+c,c+'admit'+c]
 print(kind,'class matches Python at all 1114112 code points')
expected=[[ref.code_only(s),rule(s),rule(read_text(s))] for s in cases]
data=''.join(json.dumps(s,ensure_ascii=False)+'\n' for s in cases)
env=dict(os.environ);env['LEAN_NUM_THREADS']='6'
run=subprocess.run(['lake','env','lean','--run',str(root/'tools/no_sorry_text_check.lean')],input=data,text=True,encoding='utf8',capture_output=True,cwd=root/'spec',env=env,timeout=240)
if run.returncode:raise RuntimeError(run.stderr+'\n'+run.stdout[:3000])
lines=run.stdout.split('\n')
if lines and lines[-1]=='':lines.pop()
if len(lines)!=len(cases):raise AssertionError(('line count',len(lines),len(cases),run.stdout[:1000]))
for n,(line,want) in enumerate(zip(lines,expected)):
 got=json.loads(line)
 if got!=want:raise AssertionError((n,repr(cases[n]),got,want))
print('Unicode',unicodedata.unidata_version,'differential cases',len(cases),'mismatches 0')
