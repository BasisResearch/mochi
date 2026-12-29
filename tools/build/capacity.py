"""Resource admission on the filesystem where the worker creates snapshots."""

import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass

GiB = 1 << 30


@dataclass(frozen=True)
class Capacity:
    cpus: int
    load: float
    memory: int
    free: int
    total: int
    ac: bool

    def slots(self, scratch):
        if self.cpus < 1 or not self.ac or not math.isfinite(self.load) or self.load < 0:
            return 0
        # Leave a CPU on multicore machines, 2 GiB RAM and the larger of
        # 8 GiB and 5% of the worker volume. Budget one Lean thread per slot.
        cpu = max(1, self.cpus - 1) - math.floor(self.load)
        memory = (self.memory - 2 * GiB) // (2 * GiB)
        disk = (self.free - max(8 * GiB, self.total // 20)) // max(GiB, scratch)
        return max(0, min(cpu, memory, disk))


def _linux():
    fields = Path("/proc/meminfo").read_text().splitlines()
    memory = int(next(f for f in fields if f.startswith("MemAvailable:")).split()[1]) * 1024
    cpus = len(os.sched_getaffinity(0))
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if not line.startswith("0::/"):
            continue
        group = Path("/sys/fs/cgroup")
        for part in Path(line[4:]).parts:
            if part == "..":
                break
            group = group / part
            if (group / "memory.max").is_file():
                limit = (group / "memory.max").read_text().strip()
                if limit != "max":
                    memory = min(memory, int(limit) - int((group / "memory.current").read_text()))
            if (group / "cpu.max").is_file():
                quota, period = (group / "cpu.max").read_text().split()
                if quota != "max":
                    cpus = min(cpus, int(quota) // int(period))
    return cpus, memory, _on_ac(Path("/sys/class/power_supply"))


def _on_ac(supplies):
    battery = False
    for kind in supplies.glob("*/type"):
        supply = kind.parent
        scope = supply / "scope"
        if scope.exists() and scope.read_text().strip() == "Device":
            continue
        if kind.read_text().strip() == "Battery":
            battery = True
        elif (supply / "online").is_file() and (supply / "online").read_text().strip() == "1":
            return True
    return not battery


def _darwin():
    power = subprocess.check_output(["/usr/bin/pmset", "-g", "batt"], text=True, timeout=3)
    vm = subprocess.check_output(["/usr/bin/vm_stat"], text=True, timeout=3)
    size = int(re.search(r"page size of (\d+) bytes", vm)[1])
    pages = sum(int(re.search(rf"Pages {k}:\s+(\d+)", vm)[1])
                for k in ("free", "inactive", "speculative"))
    return os.cpu_count() or 1, pages * size, "'AC Power'" in power


def sample(directory):
    cpus, memory, ac = _darwin() if sys.platform == "darwin" else _linux()
    disk = shutil.disk_usage(directory)
    return Capacity(cpus, os.getloadavg()[0], memory, disk.free, disk.total, ac)
