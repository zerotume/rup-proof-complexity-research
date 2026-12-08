"""Re-validate the logs of an existing build against tools/expected_results.json.

Usage:  python -B tools/check_logs.py <build out dir> [--allow-missing]
Reads <dir>/build_report.json (exit codes) and <dir>/logs/<Module>.log.  Prints one line per
module and exits 0 iff every module present passed and (unless --allow-missing) all modules of
the expected-results specification were present.  Source files are taken from this package;
a module whose source hash differs from the specification is reported as stale.
"""
import hashlib, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import logcheck  # noqa: E402

PKG = Path(__file__).resolve().parents[1]


def main(argv):
    if not argv or argv[0].startswith('-'):
        print(__doc__); return 2
    out = Path(argv[0]); allow_missing = '--allow-missing' in argv[1:]
    spec = json.loads((PKG / 'tools' / 'expected_results.json').read_text(encoding='utf-8'))
    report = json.loads((out / 'build_report.json').read_text(encoding='utf-8'))
    codes = {m['module']: m.get('exit_code') for m in report['modules']}
    bad, totals, missing = 0, {'axiom_reports': 0, 'negatives_verified': 0}, []
    for name, exp in spec['modules'].items():
        log = out / 'logs' / f'{name}.log'
        if name not in codes or not log.is_file():
            missing.append(name); continue
        src = PKG / 'lean' / exp['dir'] / f'{name}.lean'
        if hashlib.sha256(src.read_bytes()).hexdigest() != exp['source_sha256']:
            print(f'{name}: STALE expectation (source changed)'); bad += 1; continue
        problems, summ = logcheck.check_module_log(exp, log.read_text(encoding='utf-8', errors='replace'),
                                                   codes[name], src.read_text(encoding='utf-8'), src.name)
        totals['axiom_reports'] += summ['axiom_reports']
        totals['negatives_verified'] += summ.get('negatives_verified', 0)
        print(f'{name}: {"OK" if not problems else "FAIL"} {json.dumps(summ)}')
        for p in problems:
            print('   ', p)
        bad += bool(problems)
    if missing:
        print(f'not present in this build: {missing}')
    print('TOTAL', json.dumps(totals), 'problems in', bad, 'module(s)')
    return 1 if bad or (missing and not allow_missing) else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
