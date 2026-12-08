"""Check the package against SHA256SUMS.txt (format: `<64 hex sha256>  <relative path>`, LF).

Rejects: malformed lines, duplicate entries, absolute / drive / `..` / backslash paths, entries
resolving outside the package (e.g. through links), missing or changed files, and files present
but not listed.  Generated directories (build/, .build/, __pycache__/, .git/) are not part of the
inventory; they are reported separately and, with --strict, make the check fail.

Usage: python -B tools/verify_manifest.py [--strict]
"""
import hashlib, re, sys
from pathlib import Path, PurePosixPath

PKG = Path(__file__).resolve().parents[1]
GENERATED_DIRS = {'build', '.build', '__pycache__', '.git'}
LINE = re.compile(r'^(?P<digest>[0-9a-f]{64})  (?P<path>[^\r\n]+)$')


def parse_manifest(text):
    """Returns (entries: dict path->digest, problems: list)."""
    entries, problems = {}, []
    for no, line in enumerate(text.split('\n'), 1):
        if line == '':
            continue
        m = LINE.match(line)
        if not m:
            problems.append(f'line {no}: malformed entry {line[:80]!r}'); continue
        rel = m['path']
        pp = PurePosixPath(rel)
        if ('\\' in rel or rel.startswith('/') or re.match(r'^[A-Za-z]:', rel) or '..' in pp.parts
                or '.' in pp.parts or rel != pp.as_posix() or rel.endswith('/')):
            problems.append(f'line {no}: unsafe or non-canonical path {rel!r}'); continue
        if rel in entries:
            problems.append(f'line {no}: duplicate entry {rel!r}'); continue
        if rel.lower() in {e.lower() for e in entries}:
            problems.append(f'line {no}: entry differs only in case {rel!r}'); continue
        entries[rel] = m['digest']
    return entries, problems


def check(pkg, manifest_name='SHA256SUMS.txt', strict=False):
    pkg = Path(pkg)
    raw = (pkg / manifest_name).read_bytes()
    problems = []
    if b'\r' in raw:
        problems.append('manifest contains CR characters (expected LF line endings)')
    entries, p = parse_manifest(raw.decode('utf-8'))
    problems += p
    root = pkg.resolve()
    for rel, digest in entries.items():
        f = pkg / rel
        try:
            inside = f.resolve().is_relative_to(root)
        except OSError:
            inside = False
        if not inside:
            problems.append(f'outside the package: {rel}'); continue
        if f.is_symlink():
            problems.append(f'symbolic link: {rel}'); continue
        if not f.is_file():
            problems.append(f'missing: {rel}')
        elif hashlib.sha256(f.read_bytes()).hexdigest() != digest:
            problems.append(f'changed: {rel}')
    generated, extra = [], []
    for f in pkg.rglob('*'):
        if not f.is_file():
            continue
        rel = f.relative_to(pkg).as_posix()
        if set(f.relative_to(pkg).parts) & GENERATED_DIRS:
            generated.append(rel)
        elif rel not in entries and rel != manifest_name:
            extra.append(rel)
    problems += [f'unlisted: {e}' for e in sorted(extra)]
    if strict and generated:
        problems.append(f'{len(generated)} files in generated directories (strict mode)')
    return entries, problems, generated


def main(argv):
    strict = '--strict' in argv
    entries, problems, generated = check(PKG, strict=strict)
    print(f'{len(entries)} files listed; {len(problems)} problems')
    if generated:
        dirs = sorted({g.split('/')[0] for g in generated})
        print(f'  note: {len(generated)} files in generated directories not part of the inventory: {dirs}')
    for b in problems:
        print('  ' + b)
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
