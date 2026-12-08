"""Strict interpretation of Lean compiler logs against an explicit expected-results specification.

Used by tools/build.py; importable and testable without Lean (tools/tests/).

Design (v2.0.0-rc1, audit findings F01/F02):
  * A compiler exit code alone never establishes success or an intended rejection.
  * Axiom reports are matched against the complete, ordered list of fully qualified
    declaration names in tools/expected_results.json.  Missing, duplicate, unexpected,
    out-of-order, malformed or truncated reports are rejected, as are axioms outside the
    whitelist.  A report "does not depend on any axioms" is accepted (empty set is within
    the whitelist) and recorded as such.
  * Unprefixed output other than axiom reports must equal the specified `#check` output exactly
    (this also pins the printed statements of the audited theorems).  `sorry` is never tolerated.

Revisions in v2.0.0-rc2 (re-audit findings N02/N03):
  * Axiom lists are parsed with an explicit grammar (`parse_axiom_list`) instead of being split
    on commas: empty elements, leading/trailing/repeated separators, empty brackets, stray
    whitespace and unexpected tokens are malformed, on one line or wrapped over several.
  * Diagnostic policy.  Lean 4.36.0 prints informational messages (`#check`, `#print axioms`)
    with no position prefix (Lean/Message.lean, `SerialMessage.toString`), and everything not
    introduced by an `error`/`warning` header is checked above.  Consequently:
      - a diagnostic with an `info` header is never genuine output and is always rejected;
      - warnings are not tolerated generically.  Library and audit modules may contain exactly
        the linter warnings listed in `expected_warnings` (position, code and whitespace-
        normalised full text, continuation lines included), so unexpected output cannot hide
        in the continuation lines of a tolerated warning; any other warning is rejected.
        Positive- and negative-control modules may contain no warning at all.
  * A negative control is accepted only if the log contains, for that control, exactly one
    error diagnostic, located in the module's own source file at the specified line and
    column, inside the named declaration, of the category "decide proved the proposition
    false", with the specified proposition text.  No other error, warning, info diagnostic or
    unexplained output may appear, and the exit code must be exactly 1 (Lean's "elaboration
    errors").
"""
import hashlib, re
from pathlib import Path

ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})

# `<file>.lean:<line>:<col>: <severity>[(<code>)]: <message...>` (Windows paths contain ':')
DIAG = re.compile(r'^(?P<file>.*?\.lean):(?P<line>\d+):(?P<col>\d+): (?P<sev>error|warning|info)'
                  r'(?:\((?P<code>[^)]*)\))?:\s?(?P<first>.*)$')
REPORT_DEP = re.compile(r"^'(?P<name>[^'\s]+)' depends on axioms: \[(?P<ax>[^\]]*)\]$")
REPORT_DEP_OPEN = re.compile(r"^'(?P<name>[^'\s]+)' depends on axioms: \[(?P<ax>[^\]]*)$")
REPORT_NONE = re.compile(r"^'(?P<name>[^'\s]+)' does not depend on any axioms$")
# Accepted axiom-list grammar (text between the brackets, wrapped lines joined by one space):
#     list := name (", " name)*        name := component ("." component)*
#     component := letter-or-underscore (word char | ' | ! | ?)*  |  digits  |  «...»
# Lean 4.36.0 prints a non-empty list as `[a, b, c]` (MessageData.ofList, breaking only at the
# line after a ",") and an empty dependency set as "does not depend on any axioms"
# (Lean/Elab/Print.lean, printAxiomsOf); so `[]` and every other deviation are malformed.
_COMP = r"(?:[^\W\d][\w'!?]*|\d+|«[^»\n]+»)"
AXIOM_LIST = re.compile(rf'{_COMP}(?:\.{_COMP})*(?:, {_COMP}(?:\.{_COMP})*)*')
WRAP_CONT = re.compile(r'^[ \t]+\S')     # continuation line of a wrapped axiom list
REPORT_HINT = re.compile(r'depends on axioms|does not depend on any axioms')
DECIDE_FALSE = re.compile(r'^Tactic `decide` proved that the proposition\n(?P<prop>(?:.*\n)+?)is false\s*$')
SORRY = re.compile(r"declaration uses 'sorry'")
TOPLEVEL = re.compile(r'^(?:theorem|lemma|def|abbrev|instance|example)\b')
TOP_NAME = re.compile(r'^(?:theorem|lemma|def|abbrev|instance)\s+([^\s:(\[{]+)')
DOC_LABEL = re.compile(r'^/--\s*(?:NEGATIVE|POSITIVE)\s+`([^`]+)`')


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def norm(s):
    return ' '.join(s.split())


def parse_axiom_list(body):
    """Names in the text between the brackets of an axiom report, or None if it does not match
    the accepted grammar exactly (see AXIOM_LIST)."""
    return tuple(body.split(', ')) if AXIOM_LIST.fullmatch(body) else None


# ------------------------------------------------------------------------------------ parsing
def parse_log(text):
    """Split a log into diagnostics, axiom reports and unexplained lines.

    Returns dict(diagnostics=[{file,line,col,sev,code,message}], reports=[(name, axioms|None)],
    malformed=[str], stray=[str]).  `axioms` is a tuple of names, or () for "does not depend".
    Plain lines after a diagnostic header are continuation lines of that diagnostic, except
    lines that look like axiom reports (Lean prints `#print axioms` output unprefixed)."""
    lines = text.replace('\r\n', '\n').replace('\r', '\n').split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    diags, reports, malformed, stray = [], [], [], []
    cur = None
    i = 0
    while i < len(lines):
        s = lines[i]
        m = DIAG.match(s)
        if m:
            cur = {'file': m['file'], 'line': int(m['line']), 'col': int(m['col']), 'sev': m['sev'],
                   'code': m['code'], 'message': m['first']}
            diags.append(cur)
            i += 1
            continue
        if REPORT_HINT.search(s):
            cur = None
            if REPORT_NONE.match(s):
                reports.append((REPORT_NONE.match(s)['name'], ()))
                i += 1
                continue
            r = REPORT_DEP.match(s)
            if r:
                ax = parse_axiom_list(r['ax'])
                if ax is not None:
                    reports.append((r['name'], ax))
                else:
                    malformed.append(s)
                i += 1
                continue
            o = REPORT_DEP_OPEN.match(s)
            if o:  # a long list wrapped by Lean's formatter: it breaks only after a ","
                body, j = o['ax'], i + 1
                while (body.endswith(',') and j < len(lines) and WRAP_CONT.match(lines[j])
                       and not DIAG.match(lines[j]) and not REPORT_HINT.search(lines[j])):
                    body += ' ' + lines[j].strip(); j += 1
                ax = parse_axiom_list(body[:-1]) if body.endswith(']') else None
                if ax is not None:
                    reports.append((o['name'], ax)); i = j; continue
                malformed.append(s); i = max(j, i + 1); continue
            malformed.append(s)
            i += 1
            continue
        if cur is not None:
            cur['message'] += '\n' + s
        elif s.strip():
            stray.append(s)
        i += 1
    return {'diagnostics': diags, 'reports': reports, 'malformed': malformed, 'stray': stray}


def control_ranges(src_text):
    """Map each top-level control declaration to its (first line, last line), 1-based.

    Names come from `theorem name` or, for anonymous `example`s, from the closest preceding
    `/-- NEGATIVE|POSITIVE `name`` docstring.  A declaration extends up to the line before the
    next top-level declaration (or its leading comment block) or the closing `end`."""
    lines = src_text.replace('\r\n', '\n').split('\n')
    starts = []
    for i, s in enumerate(lines):
        if TOPLEVEL.match(s):
            m = TOP_NAME.match(s)
            name = m.group(1) if m else None
            if name is None:  # example: look upward for its docstring label
                for k in range(i - 1, -1, -1):
                    d = DOC_LABEL.match(lines[k])
                    if d:
                        name = d.group(1); break
                    if TOPLEVEL.match(lines[k]):
                        break
            starts.append((i, name))
    ranges = {}
    for idx, (i, name) in enumerate(starts):
        nxt = starts[idx + 1][0] if idx + 1 < len(starts) else len(lines)
        end = nxt - 1
        for k in range(i + 1, nxt):
            if lines[k].startswith('end '):
                end = k - 1; break
        if name in ranges:
            ranges[name] = None  # duplicate label: ambiguous
        else:
            ranges[name] = (i + 1, end + 1)
    return ranges


# ------------------------------------------------------------------------------------ checks
def check_reports(reports, expected, allowed=ALLOWED_AXIOMS, allow_no_axioms=True):
    """Exact ordered comparison of axiom reports with the expected fully qualified names."""
    problems = []
    names = [n for n, _ in reports]
    for n, ax in reports:
        bad = set(ax) - set(allowed)
        if bad:
            problems.append(f'{n} uses non-whitelisted axioms {sorted(bad)}')
        if not ax and not allow_no_axioms:
            problems.append(f'{n} reports no axioms, not permitted by policy')
    dup = sorted({n for n in names if names.count(n) > 1})
    if dup:
        problems.append(f'duplicate axiom reports: {dup}')
    missing = [n for n in expected if n not in names]
    extra = [n for n in names if n not in expected]
    if missing:
        problems.append(f'missing axiom reports ({len(missing)}): {missing}')
    if extra:
        problems.append(f'unexpected axiom reports ({len(extra)}): {extra}')
    if not (missing or extra or dup) and names != list(expected):
        problems.append('axiom reports out of the expected order (wrong declaration association)')
    return problems


def warning_key(d):
    return {'line': d['line'], 'col': d['col'], 'code': d['code'], 'message': norm(d['message'])}


def check_warnings(warnings, expected):
    """Exact ordered comparison of warning diagnostics (position, code, normalised full text)."""
    got = [warning_key(d) for d in warnings]
    if got == list(expected):
        return []
    problems = []
    for g in got:
        if g not in expected:
            problems.append(f'unexpected warning at {g["line"]}:{g["col"]}: {g["message"][:120]}')
    for e in expected:
        if e not in got:
            problems.append(f'expected warning missing or changed at {e["line"]}:{e["col"]}')
    if not problems:
        problems.append('warnings duplicated or out of the expected order')
    return problems


def check_module_log(spec, text, exit_code, source_text, source_file_name):
    """Check one module's log against its spec entry.  Returns (problems, summary)."""
    p = parse_log(text)
    problems = []
    kind = spec['kind']
    for s in p['malformed']:
        problems.append(f'malformed or truncated axiom report: {s[:160]!r}')
    # Unprefixed output other than axiom reports: only the exact expected `#check` lines.
    expected_other = list(spec.get('expected_check_output', []))
    if p['stray'] != expected_other:
        for s in p['stray']:
            if s not in expected_other:
                problems.append(f'unexplained output: {s[:160]!r}')
        for s in expected_other:
            if s not in p['stray']:
                problems.append(f'expected #check output missing: {s[:160]!r}')
        if sorted(p['stray']) == sorted(expected_other):
            problems.append('#check output out of order')
        elif not any(s not in expected_other for s in p['stray']) and not any(s not in p['stray'] for s in expected_other):
            problems.append('#check output duplicated or missing')
    if SORRY.search(text) or any('sorryAx' in ax for _, ax in p['reports']):
        problems.append("uses 'sorry'")
    foreign = [d for d in p['diagnostics'] if Path(d['file'].replace('\\', '/')).name != source_file_name]
    if foreign:
        problems.append(f'{len(foreign)} diagnostics from other files: '
                        f'{sorted({d["file"] for d in foreign})[:3]}')
    problems += check_reports(p['reports'], spec.get('axiom_reports', []),
                              allow_no_axioms=spec.get('allow_no_axiom_reports', True))
    errors = [d for d in p['diagnostics'] if d['sev'] == 'error']
    warnings = [d for d in p['diagnostics'] if d['sev'] == 'warning']
    infos = [d for d in p['diagnostics'] if d['sev'] == 'info']
    summary = {'errors': len(errors), 'warnings': len(warnings), 'axiom_reports': len(p['reports']),
               'no_axiom_reports': sum(1 for _, ax in p['reports'] if not ax)}
    if infos:   # Lean 4.36.0 never prints an `info` header (informational output is unprefixed)
        summary['info_diagnostics'] = len(infos)
        problems.append(f'{len(infos)} unexpected info diagnostics: '
                        + '; '.join(f'{d["line"]}:{d["col"]} {d["message"].splitlines()[0][:100]}' for d in infos[:5]))
    if kind in ('library', 'audit', 'positive-controls'):
        if exit_code != 0:
            problems.append(f'exit code {exit_code}, expected 0')
        if errors:
            problems.append(f'{len(errors)} error diagnostics: '
                            + '; '.join(f'{d["line"]}:{d["col"]} {d["message"].splitlines()[0][:100]}' for d in errors[:5]))
        if kind == 'positive-controls' and warnings:
            problems.append(f'{len(warnings)} warnings in a {kind} module')
        if kind != 'positive-controls':
            problems += check_warnings(warnings, spec.get('expected_warnings', []))
        return problems, summary
    if kind != 'negative-controls':
        return problems + [f'unknown module kind {kind!r}'], summary
    # ---- negative controls
    if exit_code != 1:
        problems.append(f'exit code {exit_code}, expected exactly 1 (elaboration errors only)')
    if warnings:
        problems.append(f'{len(warnings)} unexpected warnings')
    ranges = control_ranges(source_text)
    expected = spec['negatives']
    matched = {e['name']: [] for e in expected}
    unexplained = []
    for d in errors:
        hits = [e for e in expected if e['line'] == d['line'] and e['col'] == d['col']]
        if len(hits) != 1:
            unexplained.append(d); continue
        e = hits[0]
        matched[e['name']].append(d)
    for d in unexplained:
        problems.append(f'unexpected error at {d["line"]}:{d["col"]}: {d["message"].splitlines()[0][:120]}')
    verified = []
    for e in expected:
        ds = matched[e['name']]
        if not ds:
            problems.append(f'{e["name"]}: expected rejection diagnostic missing'); continue
        if len(ds) > 1:
            problems.append(f'{e["name"]}: {len(ds)} diagnostics, expected exactly one'); continue
        d = ds[0]
        r = ranges.get(e['name'])
        if r is None:
            problems.append(f'{e["name"]}: declaration not found (or ambiguous) in source'); continue
        if not (r[0] <= d['line'] <= r[1]):
            problems.append(f'{e["name"]}: diagnostic line {d["line"]} outside declaration lines {r}'); continue
        m = DECIDE_FALSE.match(d['message'] + '\n')
        if not m:
            problems.append(f'{e["name"]}: wrong diagnostic category: {d["message"].splitlines()[0][:120]!r}'); continue
        if norm(m['prop']) != norm(e['proposition']):
            problems.append(f'{e["name"]}: decided proposition differs: {norm(m["prop"])[:120]!r}'); continue
        verified.append(e['name'])
    summary['negatives_verified'] = len(verified)
    summary['negatives_expected'] = len(expected)
    return problems, summary
