"""Observe existing x86-64 functions in an owned scratch daemon with breakpoints.
No inferior calls, source changes, or on-disk binary changes. Traces stay local.
"""
import gdb, json, os, time
trace = open(os.environ['MOCHI_PHASE_TRACE'], 'w', buffering=1)
serial = 0
pids = {}
tick = os.sysconf('SC_CLK_TCK')

def emit(kind, **fields):
    fields.update(kind=kind, mono_ns=time.monotonic_ns())
    pid = fields.get('pid')
    if pid:
        try:
            status = open('/proc/'+str(pid)+'/status').read().splitlines()
            for line in status:
                if line.startswith(('VmHWM:', 'VmRSS:')):
                    k, v, *_ = line.split()
                    fields[k[:-1]+'_kib'] = int(v)
            fields['private_kib'] = sum(int(line.split()[1]) for line in open('/proc/'+str(pid)+'/smaps_rollup') if line.startswith(('Private_Clean:', 'Private_Dirty:')))
            stat = open('/proc/'+str(pid)+'/stat').read().rsplit(')',1)[1].split()
            fields['cpu_ns'] = (int(stat[11])+int(stat[12]))*1_000_000_000//tick
            tid = fields.get('tid', pid)
            sched = open('/proc/'+str(pid)+'/task/'+str(tid)+'/schedstat').read().split()
            fields['counter_tid'] = tid
            fields['task_run_ns'], fields['runqueue_wait_ns'] = map(int,sched[:2])
        except (OSError, ValueError):
            pass
    trace.write(json.dumps(fields)+'\n')

def identity():
    t=gdb.selected_thread()
    return t.ptid if t else (0,0,0)

class Returned(gdb.Breakpoint):
    def __init__(self, address, ptid, sp, cookie, name):
        self.ptid, self.sp, self.cookie, self.name = ptid, sp, cookie, name
        super().__init__('*'+hex(address), internal=True)
    def stop(self):
        if identity()!=self.ptid or int(gdb.parse_and_eval('$rsp'))!=self.sp:
            return False
        emit('return', cookie=self.cookie, symbol=self.name, pid=self.ptid[0], tid=self.ptid[1])
        self.enabled = False
        gdb.post_event(self.delete)
        return False

class Entered(gdb.Breakpoint):
    def __init__(self, name):
        self.name=name
        super().__init__('*'+name, internal=True)
    def stop(self):
        global serial
        ptid=identity(); inf=gdb.selected_inferior();pids[inf.num]=ptid[0]
        sp=int(gdb.parse_and_eval('$rsp'))
        address=int.from_bytes(bytes(inf.read_memory(sp,8)), 'little')
        serial+=1
        emit('enter', cookie=serial, symbol=self.name, pid=ptid[0], tid=ptid[1])
        Returned(address,ptid,sp+8,serial,self.name)
        return False

def exited(event):
    inf=event.inferior
    emit('exit', inferior=inf.num, pid=pids.get(inf.num,inf.pid), code=getattr(event,'exit_code',None))

gdb.events.exited.connect(exited)
for name in json.load(open(os.environ['MOCHI_PHASE_SYMBOLS'])):
    try:
        Entered(name)
    except gdb.error as error:
        emit('probe-unavailable', symbol=name, error=str(error))
emit('probes-ready')
