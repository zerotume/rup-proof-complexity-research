"""Bounded, sequential build and check of the modular Lean development.

One `lean` process at a time; each module has a timeout and a peak-memory cap, and the run
stops if host free memory drops below a floor. Module names are flat (as in the v1.0.0
release); the directory of each file is passed to Lean as its source root (`-R`).

Prerequisites (see docs/REPRODUCTION.md):
  * Lean 4.36.0 (elan resolves it from lean/lean-toolchain),
  * a checkout of open-goat/pequalnp-proofs at the pinned commit with Mathlib fetched
    (`lake exe cache get`) and `PEqualNP.Defs.SearchRUP` + `PEqualNP.Defs.ProofComplexity`
    built (`lake build PEqualNP.Defs.SearchRUP PEqualNP.Defs.ProofComplexity`).

Usage:
  python -B tools/build.py --upstream-lean <pequalnp-proofs>/lean --out <new dir> [--only A,B]
         [--skip-tests] [--cap-mib N] [--floor-mib N] [--lean <lean binary>] [--reuse-out]
  python -B tools/build.py --defs-lib <dir with PEqualNP/Defs/*.olean> --packages <.lake/packages> ...
  python -B tools/build.py --plan [--only A,B] [--skip-tests]      # print the selection, run nothing

Every module's outcome is judged against tools/expected_results.json (logic in tools/logcheck.py):
  * the source file must have the SHA-256 recorded there (otherwise the expectation is stale);
  * library, audit and positive-control modules must exit 0 with no errors, produce their .olean,
    and print exactly the expected, ordered, fully qualified `#print axioms` reports, each using
    only propext, Classical.choice, Quot.sound (no `sorry`; strict axiom-list grammar);
  * library and audit modules may contain exactly the linter warnings recorded in the
    specification (position and full text); positive controls may contain no warning;
  * negative-control modules must exit with code 1 and produce exactly one error per negative
    control, at the recorded line and column, inside the named declaration, stating that `decide`
    proved the recorded proposition false; any other diagnostic or output fails the check;
  * in every module, an `info`-severity diagnostic or unexplained output (anything other than
    the recorded `#check` output and axiom reports, which Lean prints unprefixed) fails the check.
Exit status 0 iff every *selected* module was executed and behaved as expected.
Unknown module names, an empty selection, or a non-empty output directory (without --reuse-out)
are rejected before Lean is started.
"""
import argparse, datetime, hashlib, json, os, platform, shutil, subprocess, sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import logcheck  # noqa: E402

PKG = Path(__file__).resolve().parents[1]
LEAN_DIR = PKG / 'lean'
SPEC_PATH = PKG / 'tools' / 'expected_results.json'
LEAN_VERSION = '4.36.0'

# (module, source dir, timeout s, peak cap MiB)
MODULES = [
    ('SourceRobustness', 'inherited', 300, 2304), ('StateModel', 'inherited', 300, 2304),
    ('CatalogCoverage', 'inherited', 300, 2304), ('CatalogRenaming', 'inherited', 300, 2304),
    ('CoverageSemantics', 'inherited', 300, 2304), ('OrbitCatalog', 'inherited', 300, 2304),
    ('AuditReduction', 'inherited', 300, 2304),
    ('RobDefs', 'theory', 300, 2304), ('RCores', 'theory', 300, 2304),
    ('MaskGeneric', 'tools', 300, 2304), ('MaskCores', 'tools', 300, 2304),
    ('CovGeneric', 'tools', 300, 2304),
    ('PHPFast', 'php54', 300, 2304), ('PHPCat', 'php54', 300, 2304),
    ('PHPBase', 'php54', 900, 2900), ('PHPCatMain', 'php54', 1500, 2900),
    ('CovPHP', 'php54', 300, 2304), ('CovMain', 'php54', 1500, 2304),
    ('Final', 'php54', 300, 2304),
    ('AuditBase', 'tests', 300, 2304), ('AuditCat', 'tests', 300, 2304),
    ('AuditCov', 'tests', 300, 2304), ('AuditLibrary', 'tests', 300, 2304),
    ('ControlsBase', 'tests', 300, 2304), ('ControlsCat', 'tests', 300, 2304),
    ('ControlsCov', 'tests', 300, 2304),
    ('ControlsBasePositive', 'tests', 300, 2304), ('ControlsCatPositive', 'tests', 300, 2304),
    ('ControlsCovPositive', 'tests', 300, 2304),
]
MODULE_NAMES = [m[0] for m in MODULES]


class SelectionError(ValueError):
    pass


def select_modules(only=None, skip_tests=False):
    """Validated module selection, in build order.  `only` is a comma-separated string or None."""
    if only is not None:
        req = [s.strip() for s in only.split(',')]
        if any(not s for s in req):
            raise SelectionError(f'empty module name in --only {only!r}')
        unknown = [s for s in req if s not in MODULE_NAMES]
        if unknown:
            raise SelectionError(f'unknown module(s): {unknown}; known: {MODULE_NAMES}')
        if len(set(req)) != len(req):
            raise SelectionError(f'duplicate module name(s) in --only: {req}')
    sel = [m for m in MODULES if (only is None or m[0] in req) and not (skip_tests and m[1] == 'tests')]
    if not sel:
        raise SelectionError('the effective selection is empty (check --only / --skip-tests)')
    return sel


# ---------------------------------------------------------------- memory monitoring
class Monitor:
    """Peak working set of a process and host free memory. Windows: Win32 API.
    Linux: /proc (untested). Elsewhere: no memory data (timeout still applies)."""
    def __init__(self):
        self.kind = 'win' if os.name == 'nt' else ('linux' if Path('/proc/meminfo').exists() else 'none')
        if self.kind == 'win':
            import ctypes
            from ctypes import wintypes
            class MS(ctypes.Structure):
                _fields_ = [('length', wintypes.DWORD), ('load', wintypes.DWORD)] + [(n, ctypes.c_ulonglong) for n in
                    ['totalPhys', 'availPhys', 'totalPage', 'availPage', 'totalVirtual', 'availVirtual', 'availExtended']]
            class PM(ctypes.Structure):
                _fields_ = [('cb', wintypes.DWORD), ('faults', wintypes.DWORD)] + [(n, ctypes.c_size_t) for n in
                    ['peakWS', 'workingSet', 'peakPoolPaged', 'poolPaged', 'peakPoolNonpaged', 'poolNonpaged',
                     'pagefile', 'peakPagefile']]
            self.ct, self.wt, self.MS, self.PM = ctypes, wintypes, MS, PM
            self.k32 = ctypes.WinDLL('kernel32', use_last_error=True)
            self.psapi = ctypes.WinDLL('psapi', use_last_error=True)
            self.k32.GlobalMemoryStatusEx.argtypes = [ctypes.POINTER(MS)]
            self.psapi.GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(PM), wintypes.DWORD]

    def free(self):
        if self.kind == 'win':
            m = self.MS(); m.length = self.ct.sizeof(m)
            self.k32.GlobalMemoryStatusEx(self.ct.byref(m)); return m.availPhys
        if self.kind == 'linux':
            for line in Path('/proc/meminfo').read_text().splitlines():
                if line.startswith('MemAvailable:'): return int(line.split()[1]) * 1024
        return None

    def peak(self, p):
        if self.kind == 'win':
            pm = self.PM(); pm.cb = self.ct.sizeof(pm)
            if self.psapi.GetProcessMemoryInfo(self.wt.HANDLE(int(p._handle)), self.ct.byref(pm), self.ct.sizeof(pm)):
                return pm.peakWS
            return 0
        if self.kind == 'linux':
            try:
                for line in Path(f'/proc/{p.pid}/status').read_text().splitlines():
                    if line.startswith('VmHWM:'): return int(line.split()[1]) * 1024
            except OSError:
                pass
        return 0


def lean_binary(explicit):
    """The real compiler binary (not the elan proxy), so that memory is measured on it.
    The version is checked for an explicitly supplied binary too."""
    if explicit:
        exe = Path(explicit)
        if not exe.is_file(): sys.exit(f'--lean {explicit}: no such file')
    else:
        proxy = shutil.which('lean')
        if not proxy: sys.exit('lean not found; install elan or pass --lean')
        prefix = subprocess.run([proxy, '--print-prefix'], cwd=LEAN_DIR, capture_output=True, text=True, check=True).stdout.strip()
        exe = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    ver = subprocess.run([str(exe), '--version'], capture_output=True, text=True).stdout.strip()
    if f'version {LEAN_VERSION}' not in ver: sys.exit(f'expected Lean {LEAN_VERSION}, found: {ver}')
    return exe, ver


def load_spec():
    spec = json.loads(SPEC_PATH.read_text(encoding='utf-8'))
    missing = [n for n in MODULE_NAMES if n not in spec['modules']]
    extra = [n for n in spec['modules'] if n not in MODULE_NAMES]
    if missing or extra:
        sys.exit(f'expected_results.json out of step with the module table: missing {missing}, extra {extra}')
    if set(spec['axiom_whitelist']) != set(logcheck.ALLOWED_AXIOMS):
        sys.exit('expected_results.json whitelist differs from the fixed policy')
    return spec


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(args):
    sel = select_modules(args.only, args.skip_tests)
    spec = load_spec()
    if args.plan:
        print(json.dumps({'selected_modules': [m[0] for m in sel]}))
        return 0
    if args.upstream_lean:
        up = Path(args.upstream_lean)
        defs_lib, packages = up / '.lake/build/lib/lean', up / '.lake/packages'
    else:
        defs_lib, packages = Path(args.defs_lib), Path(args.packages)
    if not (defs_lib / 'PEqualNP/Defs/SearchRUP.olean').exists():
        sys.exit(f'{defs_lib} has no PEqualNP/Defs/SearchRUP.olean; build the pinned definitions first')
    deps = [p / '.lake/build/lib/lean' for p in sorted(packages.iterdir()) if (p / '.lake/build/lib/lean').exists()]
    out = Path(args.out).resolve()
    if out.exists() and any(out.iterdir()) and not args.reuse_out:
        sys.exit(f'{out} is not empty; use a fresh output directory (or --reuse-out to accept existing artifacts)')
    (out / 'olean').mkdir(parents=True, exist_ok=True); (out / 'logs').mkdir(exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out / 'olean', defs_lib, *deps]))
    env.pop('LEAN_SRC_PATH', None)
    exe, ver = lean_binary(args.lean)
    mon = Monitor()
    report = {'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),
              'platform': platform.platform(), 'python': platform.python_version(), 'lean': exe.name,
              'lean_version': ver, 'lean_sha256': sha_file(exe),
              'expected_results_sha256': sha_file(SPEC_PATH),
              'memory_monitoring': mon.kind, 'threads': 2, 'allocator_cap_mib': 3072,
              'host_free_floor_mib': args.floor_mib, 'fresh_output': not args.reuse_out,
              'selection': {'only': args.only, 'skip_tests': args.skip_tests,
                            'selected_modules': [m[0] for m in sel]},
              'modules': []}
    ok_all = True
    for name, sub, timeout, cap in sel:
        exp = spec['modules'][name]
        cap = args.cap_mib or cap
        src = LEAN_DIR / sub / f'{name}.lean'
        olean = out / 'olean' / f'{name}.olean'
        log = out / 'logs' / f'{name}.log'
        src_sha = sha_file(src)
        rec = {'module': name, 'dir': sub, 'kind': exp['kind'], 'source_sha256': src_sha,
               'timeout_s': timeout, 'peak_cap_mib': cap}
        if src_sha != exp['source_sha256']:
            rec.update(status='stale_expectation',
                       problems=['source differs from the SHA-256 recorded in expected_results.json; review the expectation'])
            report['modules'].append(rec); ok_all = False; break
        free0 = mon.free()
        if free0 is not None and free0 < (args.floor_mib + 1000) * 1024**2:
            rec['status'] = 'refused_low_memory'; report['modules'].append(rec); ok_all = False; break
        if olean.exists() and not args.reuse_out:
            olean.unlink()  # cannot happen in a fresh directory; kept for --reuse-out symmetry
        cmd = [str(exe), '--threads=2', '-M', '3072', '-R', str(src.parent), '-o', str(olean), str(src)]
        began_wall = time.time(); began = time.monotonic(); peak = 0; minfree = free0; status = 'running'
        with log.open('w', encoding='utf-8') as fh:
            p = subprocess.Popen(cmd, cwd=LEAN_DIR, env=env, stdout=fh, stderr=subprocess.STDOUT)
            while p.poll() is None:
                peak = max(peak, mon.peak(p)); f = mon.free()
                if f is not None: minfree = min(minfree, f)
                if peak > cap * 1024**2: status = 'peak_memory_cap'
                elif f is not None and f < args.floor_mib * 1024**2: status = 'host_memory_floor'
                elif time.monotonic() - began > timeout: status = 'timeout'
                if status != 'running': p.kill(); break
                time.sleep(0.2)
            code = p.wait(timeout=30)
        text = log.read_text(encoding='utf-8', errors='replace')
        if status == 'running':
            problems, summ = logcheck.check_module_log(exp, text, code, src.read_text(encoding='utf-8'), src.name)
            if 'olean' in exp['expected_outputs']:
                if not olean.is_file() or olean.stat().st_size == 0:
                    problems.append('expected .olean output missing or empty')
                elif olean.stat().st_mtime < began_wall - 2:
                    problems.append('.olean output predates this run')
            if exp['kind'] == 'negative-controls':
                status = 'rejected_as_expected' if not problems else 'control_mismatch'
            else:
                status = 'passed' if not problems else 'failed'
            rec.update(problems=problems, **summ)
        rec.update(status=status, exit_code=code, elapsed_s=round(time.monotonic() - began, 2),
                   peak_working_set_mib=round(peak / 1024**2, 1) if peak else None,
                   min_host_free_mib=round(minfree / 1024**2, 1) if minfree else None,
                   log_sha256=sha_file(log),
                   olean_sha256=sha_file(olean) if status == 'passed' and olean.exists() else None)
        report['modules'].append(rec)
        print(json.dumps({k: rec.get(k) for k in ['module', 'status', 'elapsed_s', 'peak_working_set_mib',
                                                  'errors', 'axiom_reports', 'problems']}), flush=True)
        if status not in ('passed', 'rejected_as_expected'):
            ok_all = False
            print(text[-3000:]); break
    executed = [r['module'] for r in report['modules'] if r.get('status') in ('passed', 'rejected_as_expected')]
    report['selection']['executed_and_as_expected'] = executed
    if executed != report['selection']['selected_modules']:
        ok_all = False
    report['totals'] = {
        'axiom_reports': sum(r.get('axiom_reports', 0) for r in report['modules']),
        'library_audit_axiom_reports': sum(r.get('axiom_reports', 0) for r in report['modules'] if r['kind'] in ('library', 'audit')),
        'positive_control_axiom_reports': sum(r.get('axiom_reports', 0) for r in report['modules'] if r['kind'] == 'positive-controls'),
        'negative_controls_verified': sum(r.get('negatives_verified', 0) for r in report['modules']),
    }
    report['result'] = 'ok' if ok_all else 'FAILED'
    report['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
    (out / 'build_report.json').write_text(json.dumps(report, indent=1))
    print('RESULT', report['result'], json.dumps(report['totals']), '->', out / 'build_report.json')
    return 0 if ok_all else 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--upstream-lean'); ap.add_argument('--defs-lib'); ap.add_argument('--packages')
    ap.add_argument('--out', default=str(PKG / 'build')); ap.add_argument('--lean')
    ap.add_argument('--only'); ap.add_argument('--skip-tests', action='store_true')
    ap.add_argument('--cap-mib', type=int); ap.add_argument('--floor-mib', type=int, default=500)
    ap.add_argument('--reuse-out', action='store_true', help='allow a non-empty --out (artifacts of earlier runs may be imported)')
    ap.add_argument('--plan', action='store_true', help='validate and print the module selection; run nothing')
    a = ap.parse_args(argv)
    try:
        select_modules(a.only, a.skip_tests)
    except SelectionError as e:
        print(f'error: {e}', file=sys.stderr)
        return 2
    if not a.plan and not a.upstream_lean and not (a.defs_lib and a.packages):
        ap.error('give --upstream-lean, or both --defs-lib and --packages')
    return run(a)


if __name__ == '__main__':
    sys.exit(main())
