"""Recheck one proof export without spawning a worker on every hardware thread."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

def sample(process):
    if os.name=="nt":
        from ctypes import wintypes as w
        class Counters(ctypes.Structure):
            _fields_=[("cb",w.DWORD),("faults",w.DWORD)]+[(x,ctypes.c_size_t) for x in
                ("peak","current","a","b","c","d","commit","maxcommit","private")]
        info=Counters()
        info.cb=ctypes.sizeof(info)
        fn=ctypes.windll.psapi.GetProcessMemoryInfo
        fn.argtypes=[w.HANDLE,ctypes.POINTER(Counters),w.DWORD]
        fn.restype=w.BOOL
        if not fn(w.HANDLE(int(process._handle)),ctypes.byref(info),info.cb):
            if process.poll() is None:raise OSError("Cannot obtain private memory usage")
            return 0,0
        status=(ctypes.c_uint64*8)()
        status[0]=64
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):raise OSError("Memory status")
        return info.private,status[2]
    f=Path("/proc")/str(process.pid)/"status"
    if f.exists():
        for line in f.read_text().splitlines():
            if line.startswith("VmRSS:"):return int(line.split()[1])*1024,0
    return 0,0

def check_one(name,bindir,env,export,temp,limit_mib=5632):
    binary=bindir/(name+(".exe" if os.name=="nt" else ""))
    if not binary.is_file():raise FileNotFoundError(binary)
    if name=="nanoda_bin":
        config=temp/"nanoda.json"
        config.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(export),
            permitted_axioms=["Classical.choice","Quot.sound","propext"],unpermitted_axiom_hard_error=True,
            num_threads=1,nat_extension=True,string_extension=True)),encoding="utf-8")
        args=[str(config)]
    elif name.startswith("leanchecker"):
        args=["--from-export",str(export)]
    elif name=="lean4lean":
        args=["--import",str(export)]
    elif name in ("con-leche","con-ron"):
        args=["--verified","--jobs=1","--progress=25",str(export)]
    else:raise ValueError(name)
    start=time.monotonic();peak=0
    print(f"Starting {name} with one worker.",flush=True)
    extra={"creationflags":subprocess.BELOW_NORMAL_PRIORITY_CLASS} if os.name=="nt" else {}
    log=temp/(name+".log")
    with log.open("wb") as stream:
        p=subprocess.Popen([str(binary),*args],stdout=stream,stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,env=env,cwd=temp,**extra)
        try:
            while p.poll() is None:
                private,available=sample(p)
                peak=max(peak,private)
                if private>limit_mib*1024**2 or (0<available<3072*1024**2 and private>768*1024**2):
                    raise MemoryError(f"{name} paused at the memory guard, {private//2**20} MiB in this process")
                elapsed=time.monotonic()-start
                (temp/"current.txt").write_text(
                      f"{name} running. {elapsed:.1f} s, current {private//2**20} MiB, peak {peak//2**20} MiB.\n",encoding="utf-8")
                try:p.wait(timeout=1.5)
                except subprocess.TimeoutExpired:pass
        finally:
            if p.poll() is None:p.terminate();p.wait()
    elapsed=time.monotonic()-start
    print(log.read_text(encoding="utf8",errors="replace")[-750:],flush=True)
    status="PASS" if p.returncode==0 else "NO PASS"
    h=hashlib.sha256(binary.read_bytes()).hexdigest()
    line=f"{status} {name}, exit {p.returncode}, {elapsed:.1f} s, one worker, peak sample {peak//2**20} MiB. Binary SHA-256 {h}."
    (temp/"current.txt").write_text(line+"\n",encoding="utf-8")
    print(line,flush=True)
    return line,p.returncode
