"""Build identical benchmark sources with explicitly pinned local toolchains."""
import hashlib
import os
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROVIDERS = {
    'json': ('Json', 'encoding/json'),
    'utf8': ('Utf8', 'encoding/utf8'),
    'base64': ('Base64', 'encoding/base64'),
    'sha256': ('Sha256', 'crypto/sha256'),
    'decimal': ('DecimalCodec', 'encoding/decimal'),
    'telemetry': None,
    'inventory': None,
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def tool(args, **kwargs):
    result = subprocess.run(args, capture_output=True, timeout=180, **kwargs)
    if result.returncode:
        raise RuntimeError(f'{args}: {result.stderr.decode(errors="replace")}')
    return result

def make_package(directory, workload):
    directory.mkdir(parents=True)
    shutil.copyfile(HERE / 'driver.truss', directory / 'main.truss')
    shutil.copyfile(HERE / 'workloads' / (workload + '.truss'), directory / 'workload.truss')
    providers = [('Files', 'io/files', 'local')]
    if PROVIDERS[workload]:
        name, path = PROVIDERS[workload]
        providers.append((name, path, 'inline'))
    bindings = []
    for name, path, provider in providers:
        bindings.extend([f'    requires {name} from "truss/{path}" version "1.0.0"',
                         f'    bind {name} to provider "truss/{path}/{provider}" version "1.0.0"'])
    (directory / 'package.truss').write_text('\n'.join([f'package "eval-{workload}" {{', *bindings, '}', '']))

def resolve(bootstrap, root, directory):
    env = dict(os.environ, TRUSS_LIBRARY_ROOT=str(root))
    tool([bootstrap, 'lock', '--offline', directory], env=env)
    tool([bootstrap, 'fetch', '--offline', '--locked', directory], env=env)

def build_suite(args):
    versions = {}
    for workload in PROVIDERS:
        builds = {}
        for label, compiler, root in [
            ('old', args.baseline, args.baseline_root),
            ('new', args.candidate, args.baseline_root),
            ('updated_library', args.candidate, args.candidate_root),
        ]:
            directory = args.out / 'builds' / workload / label
            make_package(directory, workload)
            resolve(args.bootstrap, root, directory)
            lock = sha(directory / 'package.lock')
            if label == 'updated_library' and lock == builds['new']['lock_sha256']:
                continue
            # Ordinary build creates evidence if required. Rebuild from replay and compare both images.
            tool([compiler, 'build', directory])
            tool([compiler, 'build', directory, '--replay-only', '-o', directory / 'worker'])
            default_image = directory / 'build/aarch64-apple-darwin' / ('eval-' + workload)
            if sha(default_image) != sha(directory / 'worker'):
                raise ValueError(f'{workload}/{label}: replay build changed the executable')
            builds[label] = {'lock_sha256': lock, 'binary_sha256': sha(directory / 'worker')}
        if builds['old']['lock_sha256'] != builds['new']['lock_sha256']:
            raise ValueError(f'{workload}: different dependencies in compiler-only comparison')
        versions[workload] = builds
        print(f'Built and replayed {workload}.', flush=True)
    return versions
