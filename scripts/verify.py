#!/usr/bin/env python3
"""Build and verify YAND-Lean; record stable inputs, commands, logs, and axioms."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
CORE_CHECKS = {'Imports', 'Complete', 'AllAxioms'}
TARGET_MAP = ROOT / 'verification' / 'target-map.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    paths = [ROOT / x for x in ('YAND.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json')]
    paths += sorted((ROOT / 'YAND').rglob('*.lean'))
    paths += sorted((ROOT / 'checks').glob('*.lean'))
    paths += [Path(__file__).resolve(), TARGET_MAP]
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in paths}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2, help='Concurrent independent Lean checks')
    parser.add_argument('--quick', action='store_true', help='Only Imports, AllAxioms, and Complete')
    parser.add_argument('--output', type=Path, help='New directory for logs (must not exist)')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    checks = sorted((ROOT / 'checks').glob('*.lean'))
    missing = CORE_CHECKS - {p.stem for p in checks}
    if missing:
        parser.error('Missing required checks: ' + ', '.join(sorted(missing)))
    if args.quick:
        checks = [p for p in checks if p.stem in CORE_CHECKS]
    targets = json.loads(TARGET_MAP.read_text(encoding='utf-8'))
    required = {'FullPaperValidation.checked_' + item['field'] for item in targets}
    if len(required) != 38 or len(required) != len(targets):
        parser.error('Expected 38 distinct target fields')
    module_count = 1 + len(list((ROOT / 'YAND').rglob('*.lean')))
    now = datetime.now(timezone.utc)
    out = args.output or ROOT / '.verification' / now.strftime('%Y%m%dT%H%M%S.%fZ')
    out.mkdir(parents=True, exist_ok=False)
    baseline = inputs()
    record = {'started_utc': now.isoformat(), 'scope': 'quick' if args.quick else 'full',
              'source_sha256': baseline, 'allowed_axioms': sorted(ALLOWED), 'runs': [],
              'status': 'RUNNING'}

    def save():
        (out / 'summary.json').write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')

    def run(name, command):
        started = time.monotonic()
        log = out / (name + '.log')
        with log.open('wb') as stream:
            process = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text(encoding='utf-8', errors='replace')
        reports = re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", text, re.MULTILINE)
        forbidden = {}
        for declaration, axioms in reports:
            names = {s.strip() for s in axioms.split(',') if s.strip()}
            if names - ALLOWED:
                forbidden[declaration] = sorted(names - ALLOWED)
        # Lean's audit emits one report per declaration, plus empty-axiom reports.
        result = {'name': name, 'command': command, 'exit_code': process.returncode,
                  'elapsed_seconds': round(time.monotonic() - started, 3),
                  'log': log.name, 'log_sha256': sha(log),
                  'axiom_reports': len(reports), 'forbidden_axioms': forbidden,
                  'passed': process.returncode == 0 and not forbidden and 'sorryAx' not in text}
        if name == 'AllAxioms':
            module = re.search(r'LEAN MODULE COVERAGE PASSED: (\d+) project modules\.', text)
            decl = re.search(r'PROJECT AXIOM AUDIT PASSED: (\d+) declarations\.', text)
            result.update(modules=int(module[1]) if module else None,
                          declarations=int(decl[1]) if decl else None)
            names = {d for d, _ in reports}
            result['passed'] &= (result['modules'] == module_count
                                 and result['declarations'] == len(reports) == len(names)
                                 and 'YAND.main_theorem' in names)
        if name == 'Complete':
            checked = {d for d, _ in reports if d.startswith('FullPaperValidation.checked_')}
            result['checked_fields'] = len(checked)
            result['passed'] &= (checked == required and len(reports) == len(required) + 2
                                 and {'YAND.main_theorem', 'checkedMain'} <= {d for d, _ in reports})
        print(f"{'PASS' if result['passed'] else 'FAIL'} {name} ({result['elapsed_seconds']:.1f}s)", flush=True)
        return result

    save()
    try:
        record['runs'].append(run('build', ['lake', 'build']))
        save()
        if not record['runs'][-1]['passed']:
            raise RuntimeError('Build failed; see build.log')
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = [pool.submit(run, p.stem, ['lake', 'env', 'lean', p.relative_to(ROOT).as_posix()])
                       for p in checks]
            for future in futures:
                record['runs'].append(future.result())
                save()
        record['inputs_stable'] = inputs() == baseline
        record['check_files'] = len(checks)
        record['status'] = 'PASS' if record['inputs_stable'] and all(r['passed'] for r in record['runs']) else 'FAIL'
    except Exception as exc:
        record['status'] = 'FAIL'
        record['error'] = f'{type(exc).__name__}: {exc}'
    finally:
        record['finished_utc'] = datetime.now(timezone.utc).isoformat()
        save()
    print(f"{record['status']}: {out / 'summary.json'}", flush=True)
    return 0 if record['status'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
