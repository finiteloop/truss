#!/usr/bin/env python3
"""Time one million RLE telemetry packets from a real file to a real file."""
import argparse
import hashlib
import json
import random
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from builders import HERE, make_package, resolve, sha, tool
from corpora import U16
from run import balanced_orders, comparison, write_json

def generate(path, packets):
    # Generate expected output directly from the samples used to encode each packet.
    # 1021 packet templates keep generation cheap and exercise varying lengths and alignments.
    rng = random.Random(612)
    templates = []
    for i in range(1021):
        runs = [(rng.randrange(1,40),rng.randrange(256)) for _ in range(1+rng.randrange(22))]
        plain = b''.join(bytes([sample])*count for count,sample in runs)
        wrong_length = i%67 == 0
        body = U16.pack(len(plain)+int(wrong_length))+bytes(x for pair in runs for x in pair)
        expected = b'\0' if wrong_length else b'\1'+plain
        templates.append((U16.pack(len(body))+body,U16.pack(len(expected))+expected))
    digest = hashlib.sha256()
    total = 0
    with path.open('xb') as f:
        for _ in range(packets):
            record, expected = templates[rng.randrange(len(templates))]
            f.write(record)
            digest.update(expected)
            total += len(expected)
    return total, digest.hexdigest()

def fingerprint(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):
            h.update(block)
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('baseline','candidate','bootstrap','baseline-root','out'):
        p.add_argument('--'+n,type=lambda s:Path(s).resolve(),required=True)
    p.add_argument('--packets',type=int,default=1000000)
    p.add_argument('--pairs',type=int,default=6)
    args=p.parse_args()
    if args.packets<1 or args.pairs<2 or args.pairs%2:
        p.error('use a positive packet count and a positive even pair count')
    args.out.mkdir(parents=True,exist_ok=False)
    binaries={}
    locks={}
    for label,compiler in [('old',args.baseline),('new',args.candidate)]:
        pkg=args.out/label
        make_package(pkg,'telemetry')
        shutil.copyfile(HERE/'telemetry_stream.truss',pkg/'main.truss')
        resolve(args.bootstrap,args.baseline_root,pkg)
        locks[label]=sha(pkg/'package.lock')
        binaries[label]=pkg/'worker'
        tool([compiler,'build',pkg])
        tool([compiler,'build',pkg,'--replay-only','-o',binaries[label]])
        for truncated in [b'\x10', b'\x03\0AB']:
            test=subprocess.run([binaries[label]],input=truncated,capture_output=True,timeout=10)
            if test.returncode != 2:
                raise RuntimeError(f'{label}: truncated stream returned {test.returncode}')
    if locks['old']!=locks['new']:
        raise ValueError('dependency locks differ')
    rows=[]
    with tempfile.TemporaryDirectory(dir=args.out) as temp:
        data=Path(temp)/'input.bin'
        out=Path(temp)/'output.bin'
        nbytes,expected=generate(data,args.packets)
        metadata={'packets':args.packets,'input_bytes':data.stat().st_size,'input_sha256':fingerprint(data),
                  'output_bytes':nbytes,'output_sha256':expected,'lock_sha256':locks['old']}
        orders=[('old','new')]+balanced_orders(['old','new'],args.pairs,random.Random(6223))
        for trial, order in enumerate(orders):
            for pos,label in enumerate(order):
                with data.open('rb') as src,out.open('xb') as dst:
                    start=time.perf_counter_ns()
                    subprocess.run([binaries[label]],stdin=src,stdout=dst,timeout=120,check=True)
                elapsed=(time.perf_counter_ns()-start)/1e9
                if out.stat().st_size != nbytes or fingerprint(out)!=expected:
                    raise ValueError(f'{label}: wrong streamed output')
                out.unlink()
                if trial:
                    rows.append({'round':trial,'position':pos+1,'version':label,'seconds':elapsed})
            print(f'Stream pair {trial}/{args.pairs} verified.',flush=True)
    result=comparison(rows,'old','new',sha(binaries['old'])==sha(binaries['new']))
    write_json(args.out/'stream.json',dict(metadata=metadata,comparison=result,timings=rows))
    print(json.dumps(result),flush=True)

if __name__=='__main__':
    main()
