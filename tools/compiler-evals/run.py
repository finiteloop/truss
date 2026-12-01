#!/usr/bin/env python3
"""Compare local ARM64 Truss toolchains with exactly the same benchmark programs."""
import argparse
import csv
import itertools
import json
import platform
import random
import shutil
import signal
import statistics
import subprocess
import time
from pathlib import Path

from builders import HERE, PROVIDERS, build_suite, resolve, sha, tool
from corpora import Corpus, corpus

EVAL_SEEDS = [17, 29, 53, 101]
TIMING_SEED = 8191

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

def execute(binary, data):
    start = time.perf_counter_ns()
    result = subprocess.run([binary], input=data, capture_output=True, timeout=60)
    return result, (time.perf_counter_ns()-start)/1e9

def checked(binary, sample, passes):
    data = sample.payload(passes)
    expected = sample.expected(passes)
    result, seconds = execute(binary, data)
    if result.returncode or result.stdout != expected:
        raise ValueError(f'{binary}: exit {result.returncode}, expected {len(expected)} bytes; '
                         f'got {len(result.stdout)}. stderr: {result.stderr[:200]!r}')
    return seconds

def binary(args, case, label):
    return args.out/'builds'/case/label/'worker'

def eval_workloads(args, builds):
    checks = []
    for case, workers in builds.items():
        counts = {}
        for seed in EVAL_SEEDS:
            sample = Corpus(case, corpus(case, seed))
            for label in workers:
                checked(binary(args, case, label), sample, 2)
            counts[str(seed)] = len(sample.records)
        for label in workers:
            worker = binary(args, case, label)
            checked(worker, Corpus(case, []), 1)
            for bad in [b'', b'\0\0', b'\1\0\1', b'\1\0\2\0Z']:
                got, _ = execute(worker, bad)
                if got.returncode != 2 or got.stdout:
                    raise ValueError(f'{case}/{label}: malformed frame accepted or produced unexpected output')
        checks.append(dict(workload=case, records_by_seed=counts, versions=list(workers),
                           empty_corpus=True, malformed_frames=4))
    return checks

def eval_compilers(args):
    results = []
    for label, compiler in [('old',args.baseline),('new',args.candidate)]:
        root = args.out/'checks'/label
        for name in ['unsafe-index','false-contract']:
            package = root/name
            package.mkdir(parents=True)
            (package/'package.truss').write_text(f'package "{name}" {{}}\n')
            if name == 'unsafe-index':
                shutil.copyfile(HERE/'checks/unsafe-index.truss', package/'main.truss')
            else:
                source = (HERE/'workloads/inventory.truss').read_text().split('function scenario(')[0]
                true_claim = 'to_natural(stock) + 480 }'
                if source.count(true_claim) != 1:
                    raise RuntimeError('inventory contract changed; review the negative control')
                (package/'main.truss').write_text(source.replace(true_claim,'to_natural(stock) + 481 }')
                                                  + '\nfunction main() -> UInt8 { 0 }\n')
            resolve(args.bootstrap, args.baseline_root, package)
            if name == 'unsafe-index':
                image = package/'worker'
                tool([compiler,'build',package,'-o',image])
                for data, code, output in [(b'\0\1',0,b'b'),(b'\2\0',0,b'Q'),(b'\0\2',-signal.SIGTRAP,b'')]:
                    got,_ = execute(image,data)
                    if got.returncode != code or got.stdout != output:
                        raise ValueError(f'{label}: changed-index check failed ({got.returncode}, {got.stdout!r})')
            else:
                got = subprocess.run([compiler,'check',package],capture_output=True,timeout=60)
                diagnostic = (got.stderr+got.stdout).decode(errors='replace').lower()
                if got.returncode == 0 or 'postcondition' not in diagnostic:
                    raise ValueError(f'{label}: expected a rejected postcondition; got {diagnostic!r}')
            results.append({'version':label,'check':name,'pass':True})
    return results

def balanced_orders(labels, count, rng):
    # Each complete block includes every possible order exactly once.
    orders = list(itertools.permutations(labels))
    full = []
    while len(full)<count:
        cycle = orders.copy()
        rng.shuffle(cycle)
        full.extend(cycle)
    return full[:count]

def time_workloads(args, builds):
    rng = random.Random(13482)
    schedules, samples, passes = {}, {}, {}
    for case, versions in builds.items():
        sample = Corpus(case, corpus(case, TIMING_SEED))
        samples[case] = sample
        worker = binary(args,case,'old')
        count = 4
        # Grow beyond startup noise before choosing one common pass count per workload.
        while True:
            elapsed = checked(worker,sample,count)
            if elapsed >= .035 or count >= 32768:
                break
            count *= 2
        passes[case] = max(1,min(65535,round(count*args.target_ms/(elapsed*1000))))
        for version in versions:
            checked(binary(args,case,version),sample,passes[case])
        schedules[case] = balanced_orders(list(versions), args.pairs, rng)
    with (args.out/'runtime.csv').open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=['round','workload','position','version','passes','records_per_pass','seconds'])
        writer.writeheader()
        for trial in range(args.pairs):
            cases = list(builds)
            rng.shuffle(cases)
            for case in cases:
                sample = samples[case]
                for pos, label in enumerate(schedules[case][trial]):
                    elapsed = checked(binary(args,case,label),sample,passes[case])
                    writer.writerow(dict(round=trial+1,workload=case,position=pos+1,version=label,
                                         passes=passes[case],records_per_pass=len(sample.records),seconds=elapsed))
            f.flush()
            print(f'Timing round {trial+1}/{args.pairs} verified.', flush=True)
    return passes

def time_builds(args):
    rng = random.Random(42951)
    rows = []
    for case in ['inventory','decimal','json']:
        images = {'old':args.baseline,'new':args.candidate}
        for pair,order in enumerate(balanced_orders(list(images),6,rng)):
            for pos,label in enumerate(order):
                pkg = args.out/'builds'/case/label
                dest = pkg/'timed-build'
                start = time.perf_counter_ns()
                tool([images[label],'build',pkg,'--replay-only','-o',dest])
                elapsed = (time.perf_counter_ns()-start)/1e9
                if sha(dest) != sha(pkg/'worker'):
                    raise ValueError('timed replay produced a different executable')
                rows.append(dict(workload=case,round=pair+1,position=pos+1,version=label,seconds=elapsed))
    write_json(args.out/'build-times.json',rows)
    return rows

def comparison(rows, baseline, candidate, same_binary):
    a={int(r['round']):float(r['seconds']) for r in rows if r['version']==baseline}
    b={int(r['round']):float(r['seconds']) for r in rows if r['version']==candidate}
    if a.keys()!=b.keys() or not a:
        raise ValueError('unpaired timings')
    savings=[100*(1-b[i]/a[i]) for i in a]
    rng=random.Random(441)
    bootstrap=sorted(statistics.median(rng.choices(savings,k=len(savings))) for _ in range(5000))
    lo, hi = bootstrap[124],bootstrap[4875]
    middle=statistics.median(savings)
    result='inconclusive'
    if same_binary: result='identical binary'
    elif lo>0 and middle>=5: result='faster'
    elif hi<0 and middle<=-5: result='slower'
    elif lo>=-5 and hi<=5: result='within 5%'
    return dict(baseline_ms=1000*statistics.median(a.values()), candidate_ms=1000*statistics.median(b.values()),
                paired_saved_pct=middle, interval_95_pct=[lo,hi], wins=sum(x>0 for x in savings),
                pairs=len(a),result=result)

def summarize(args, builds, compile_rows):
    with (args.out/'runtime.csv').open() as f:
        rows=list(csv.DictReader(f))
    result={}
    for case,versions in builds.items():
        group=[r for r in rows if r['workload']==case]
        pairs={'compiler':('old','new')}
        if 'updated_library' in versions:
            pairs.update(library=('new','updated_library'), combined=('old','updated_library'))
        result[case]={}
        for name,(a,b) in pairs.items():
            identical=versions[a]['binary_sha256']==versions[b]['binary_sha256']
            result[case][name]=comparison(group,a,b,identical)
    write_json(args.out/'results.json',result)
    lines=['# Truss compiler evaluation', '',
           '| Workload | Original compiler | Updated compiler | Paired time saved | Exploratory 95% interval | Finding |',
           '| --- | ---: | ---: | ---: | ---: | --- |']
    def row(name, values):
        lo,hi=values['interval_95_pct']
        return f"| {name} | {values['baseline_ms']:.2f} ms | {values['candidate_ms']:.2f} ms | {values['paired_saved_pct']:+.1f}% | {lo:+.1f}% to {hi:+.1f}% | {values['result']} |"
    lines.extend(row(case,values['compiler']) for case,values in result.items())
    lines.extend(['','The compiler-only table uses identical benchmark sources, inputs and dependency locks on both sides. Each millisecond figure is a median process time. Each percentage is the median of paired time reductions, so it can differ from the ratio of the two medians. Positive percentages mean less time.','',
                  '## Decimal attribution','','| Change | Before | After | Paired time saved | Exploratory 95% interval | Finding |','| --- | ---: | ---: | ---: | ---: | --- |',
                  row('Library change under the updated compiler',result['decimal']['library']),
                  row('Compiler and library together',result['decimal']['combined']),
                  '', '## Compiler rebuild time','','| Verified offline replay build | Original | Updated |','| --- | ---: | ---: |'])
    for case in ['inventory','decimal','json']:
        v=comparison([r for r in compile_rows if r['workload']==case],'old','new',False)
        lines.append(f"| {case} | {v['baseline_ms']:.1f} ms | {v['candidate_ms']:.1f} ms |")
    lines += ['','Build times are medians of six runs per compiler per package with a warm proof cache. They include reading the package, verification, native code generation and writing the executable.',
              '', '## Eval coverage','',
              'Both compilers built the accepted programs and replayed them to identical images within each configuration. Each executable matched its independent Python oracle on four fixed seeds, an empty corpus, malformed framing and every timing run. Checks cover complete first-pass record outputs and a checksum on every pass. Both compilers also rejected a deliberately false inventory contract and preserved a runtime trap after a previously checked index was changed.',
              '', f'Timing used {args.pairs} paired rounds with warm input on {platform.machine()} macOS {platform.mac_ver()[0]}. Build, input generation and oracle comparisons were outside the runtime timer. Timings include process startup, reading a small corpus, processing repeated records in memory and writing the first pass of outputs. These measurements do not estimate disk throughput or LLM authoring ability. Intervals are per-workload paired bootstrap estimates. A speedup or slowdown label requires at least 5% median change and an interval excluding zero. Different workloads have different operation counts.',
              '', 'Raw runtime samples and exact counts are in `runtime.csv`. Compiler hashes, dependency locks, eval counts and final executable hashes are in `manifest.json`.']
    (args.out/'RESULTS.md').write_text('\n'.join(lines)+'\n')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('baseline','candidate','bootstrap','baseline-root','candidate-root','out'):
        p.add_argument('--'+name, type=lambda s: Path(s).resolve(), required=True)
    p.add_argument('--pairs',type=int,default=12)
    p.add_argument('--target-ms',type=int,default=120)
    p.add_argument('--eval-only',action='store_true')
    args=p.parse_args()
    if args.pairs < 6 or args.pairs%6 or not 20<=args.target_ms<=1000:
        p.error('--pairs must be a positive multiple of six and --target-ms must be 20 to 1000')
    args.out.mkdir(parents=True,exist_ok=False)
    builds=build_suite(args)
    workloads=eval_workloads(args,builds)
    compiler_checks=eval_compilers(args)
    candidate_locks = {
        case: sha(args.out / 'builds' / case / 'updated_library' / 'package.lock')
        for case in builds
    }
    manifest={'platform':platform.platform(),'toolchains':{label:{'path':str(path),'sha256':sha(path)}
              for label,path in [('old',args.baseline),('new',args.candidate),('bootstrap',args.bootstrap)]},
              'suite_sources':{str(p.relative_to(HERE)):sha(p) for p in sorted(HERE.rglob('*'))
                               if p.suffix in ('.truss','.py')},
              'builds':builds,'candidate_root_lock_sha256':candidate_locks,'workload_checks':workloads,'compiler_checks':compiler_checks,
              'eval_seeds':EVAL_SEEDS,'timing_seed':TIMING_SEED}
    write_json(args.out/'manifest.json',manifest)
    print('All correctness and compiler checks passed.',flush=True)
    if not args.eval_only:
        time_workloads(args,builds)
        compile_rows=time_builds(args)
        summarize(args,builds,compile_rows)
        print(args.out/'RESULTS.md', flush=True)

if __name__=='__main__':
    main()
