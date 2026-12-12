#!/bin/sh
# C27-R-concurrency: read-only box evidence. No tokens or process environments.
set -u
section() { printf '\n=== %s ===\n' "$1"; }
section clock
id
date -Is
uptime
section journal-request123-window
journalctl -u mochid --since '2026-12-12 06:30:00' --until '2026-12-12 13:40:00' --no-pager -o short-iso-precise
section recent-mochid-journal
journalctl -u mochid --since '2026-12-12 13:40:00' --no-pager -o short-iso-precise -n 200
section units
systemctl list-units --all --no-pager 'mochid*'
for unit in mochid.service mochid-project@mochi.service; do
  section "$unit"
  systemctl show "$unit" -p MainPID -p ExecStart -p FragmentPath -p ActiveEnterTimestamp -p CPUUsageNSec -p MemoryCurrent -p MemoryPeak -p MemoryMax -p ControlGroup -p CPUWeight -p IOWeight -p TasksCurrent -p EnvironmentFiles
  pid=$(systemctl show "$unit" -p MainPID --value)
  case "$pid" in ''|0|*[!0-9]*) continue;; esac
  section "proc-$pid"
  cat "/proc/$pid/status" "/proc/$pid/stat" "/proc/$pid/io" "/proc/$pid/schedstat" "/proc/$pid/wchan"
  ps -L -p "$pid" -o pid,tid,psr,pcpu,stat,wchan:30,comm
  # A forked planner's CPU and RSS are separate from the parent process.
  for taskdir in /proc/"$pid"/task/*; do
    test -r "$taskdir/children" || continue
    for childpid in $(cat "$taskdir/children"); do
      case "$childpid" in ''|*[!0-9]*) continue;; esac
      section "mochid-$pid-child-$childpid"
      cat "/proc/$childpid/status" "/proc/$childpid/stat" "/proc/$childpid/io" "/proc/$childpid/schedstat" "/proc/$childpid/wchan" 2>/dev/null
      ps -L -p "$childpid" -o pid,tid,psr,pcpu,stat,wchan:30,comm
    done
  done
  cg=$(systemctl show "$unit" -p ControlGroup --value)
  for name in cpu.stat cpu.max cpu.pressure memory.events memory.current memory.peak memory.pressure io.stat io.pressure; do
    test -r "/sys/fs/cgroup$cg/$name" && { printf '\n%s\n' "$name"; cat "/sys/fs/cgroup$cg/$name"; }
  done
done
section host-counters
cat /proc/loadavg /proc/meminfo /proc/pressure/cpu /proc/pressure/memory /proc/pressure/io /proc/diskstats
section fleet-check-journal
journalctl -t fleet-check --since '2026-12-12 06:30:00' --until '2026-12-12 13:40:00' --no-pager -o short-iso-precise
section mochi-copy-locations
ls -ld /srv/mochi /srv/mochi/.mochi /srv/mochi/.mochi/objects /srv/mochi/.mochi/log /root/c27* /tmp/c27* /opt/mochi/bin /usr/local/bin/fleet-run 2>/dev/null
ls /root/c27s4 /root/c27r /root/c27-resolve /srv/mochi 2>/dev/null
section diagnostic-tools
command -v fleet-run perf pidstat iostat sar strace python3 mochid mochi
df -h / /tmp /srv/mochi
