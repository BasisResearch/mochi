#!/bin/sh
# Read-only, queue attribution capture, last 18 hours. No environment, tokens, argv, payloads,
# store contents, service changes, process changes, or replay on production.
set -u
printf '\n=== clocks ===\n'
date -Is
date -u -Is
uptime
printf '\n=== production service scheduling and limits ===\n'
systemctl show mochid.service -p MainPID -p InvocationID -p ActiveEnterTimestamp -p ControlGroup -p Slice -p Nice -p CPUSchedulingPolicy -p CPUSchedulingPriority -p CPUWeight -p StartupCPUWeight -p CPUQuotaPerSecUSec -p CPUQuotaPeriodUSec -p AllowedCPUs -p EffectiveCPUs -p CPUUsageNSec -p MemoryCurrent -p MemoryMax -p TasksCurrent -p FragmentPath -p DropInPaths
mochi_sched_pid=$(systemctl show mochid.service -p MainPID --value)
case "$mochi_sched_pid" in
 ''|0|*[!0-9]*) printf 'no live daemon pid\n' ;;
 *)
  printf '\n=== executable and store metadata only ===\n'
  readlink "/proc/$mochi_sched_pid/exe"
  sha256sum "/proc/$mochi_sched_pid/exe"
  ls -l /srv/mochid/bin/mochid /srv/mochid/bin/mochi /srv/mochi/.mochi/objects /srv/mochi/.mochi/log
  python3 - "$mochi_sched_pid" <<'PY'
import json,os,sys,time
from pathlib import Path
parent=int(sys.argv[1]);known={parent}

def read(path):
 try:return Path(path).read_text().strip()
 except OSError:return None

def groups(pid):
 text=read(f'/proc/{pid}/cgroup') or ''
 for line in text.splitlines():
  if line.startswith('0::'):
   root=Path('/sys/fs/cgroup');d=root/line[3:].lstrip('/')
   while d!=root.parent:
    yield str(d)
    if d==root:break
    d=d.parent

for turn in range(3):
 stamp=time.monotonic_ns();cg=set(groups(parent));cg.add('/sys/fs/cgroup/fleet.slice')
 row={'kind':'sample','mono_ns':stamp,'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'loadavg':read('/proc/loadavg'),'host_cpu':(read('/proc/stat') or '').splitlines()[:1],'host_pressure':{k:read('/proc/pressure/'+k) for k in ['cpu','io','memory']},'cpus_online':read('/sys/devices/system/cpu/online'),'processes':{},'cgroups':{}}
 for pid in list(known):
  try:
   for task in Path(f'/proc/{pid}/task').iterdir():known.update(map(int,(task/'children').read_text().split()))
  except OSError:pass
 for pid in sorted(known):
  stat=read(f'/proc/{pid}/stat')
  if stat is None:continue
  fields=stat.rsplit(')',1)[1].split()
  status=read(f'/proc/{pid}/status') or ''
  row['processes'][pid]={'stat':stat,'schedstat':read(f'/proc/{pid}/schedstat'),'cgroup':read(f'/proc/{pid}/cgroup'),'wchan':read(f'/proc/{pid}/wchan'),'io':read(f'/proc/{pid}/io'),'status': '\n'.join(s for s in status.splitlines() if s.startswith(('Name:','State:','Threads:','Cpus_allowed_list:','VmRSS:','VmHWM:','voluntary_ctxt_switches:','nonvoluntary_ctxt_switches:'))),'threads':{}}
  try:
   for task in Path(f'/proc/{pid}/task').iterdir():
    row['processes'][pid]['threads'][task.name]={'stat':read(task/'stat'),'schedstat':read(task/'schedstat'),'wchan':read(task/'wchan')}
  except OSError:pass
 for group in sorted(cg):
  row['cgroups'][group]={n:read(Path(group)/n) for n in ['cpu.max','cpu.weight','cpu.stat','cpu.pressure','cpuset.cpus.effective','memory.events']}
 print(json.dumps(row),flush=True)
 if turn<2:time.sleep(5)
PY
 ;;
esac
printf '\n=== safe journal summaries, UTC, last 18 hours ===\n'
journalctl --no-pager --utc -o short-iso-precise -u mochid.service --since '18 hours ago' | awk '/mochid: ready on|mochid: attempt kind=|mochid: request id=|mochid: boot|mochid: planning pool|mochid: flags table:|mochid: commit batch=|mochid: tab:|mochid: a request|mochid: a planning attempt|mochid: objects:|mochid: footprint|mochid: foot:|mochid: repair-refused|Started mochid|Stopped mochid|Starting mochid|Stopping mochid/'
