"""Deterministic single-file assembly of the L-pcx-726 candidate (Step 4).

Inputs (inside this package, hashed in the output manifest):
  lean/inherited/{SourceRobustness,AuditReduction,CatalogCoverage,StateModel,CatalogRenaming,
                  CoverageSemantics,OrbitCatalog}.lean   (byte-identical copies of frozen v1.0.0)
  lean/{theory,tools,php54}/{RobDefs,RCores,MaskGeneric,MaskCores,PHPFast,PHPCat,PHPBase,
           PHPCatMain,CovGeneric,CovPHP,CovMain,Final}.lean   (this study, modular, kernel-checked)
  submission/closure.txt   (constants the final theorem rests on, from a kernel dependency walk)
  submission/statement.txt (the posted statement of task L-pcx-726)

Mechanical transformations only (each listed in the manifest):
  T1 drop import lines; T2 drop every comment; T3 drop `#print` diagnostic commands;
  T4 nest inherited namespaces under the task namespace (`namespace PEqualNP.Outside.L_meta_9208`
     -> `namespace L_meta_9208`, opens rewritten to the nested full name);
  T5 this study's files: drop their own `namespace PEqualNP.Outside.L_pcx_726` lines, wrap each
     file in `section <File>` ... `end <File>`;
  T6 release `sem_leaf`: same statement, proof inlined from the release's own `cover_minimal`
     leaf case, so the inductive `Cover` (a user data type) is not needed;
  T7 prune declarations outside closure.txt, extended until no kept text names a dropped
     declaration (by last name component), so name resolution of kept text cannot change.
Output: build/assembled/L_pcx_726.lean (UTF-8, LF) + a .manifest.json beside it.
Usage: python -B tools/assemble.py [--no-prune] [--out PATH]
"""
import hashlib, json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
WS = HERE.parent  # package root
REL = ['SourceRobustness', 'AuditReduction', 'CatalogCoverage', 'StateModel', 'CatalogRenaming',
       'CoverageSemantics', 'OrbitCatalog']
MINE = ['RobDefs', 'RCores', 'MaskGeneric', 'MaskCores', 'PHPFast', 'PHPCat', 'PHPBase', 'PHPCatMain',
        'CovGeneric', 'CovPHP', 'CovMain', 'Final']
TASK = 'PEqualNP.Outside.L_pcx_726'
OUT = Path(sys.argv[sys.argv.index('--out') + 1]) if '--out' in sys.argv else WS / 'build/assembled/L_pcx_726.lean'

def src(name):
    if name in REL: return WS / 'lean/inherited' / f'{name}.lean'
    for d in ('theory', 'tools', 'php54'):
        if (WS / 'lean' / d / f'{name}.lean').exists(): return WS / 'lean' / d / f'{name}.lean'
    raise FileNotFoundError(name)

def strip_comments(t):
    out, i, depth = [], 0, 0
    while i < len(t):
        if depth:
            if t.startswith('/-', i): depth += 1; i += 2
            elif t.startswith('-/', i): depth -= 1; i += 2
            else:
                if t[i] == '\n': out.append('\n')
                i += 1
        elif t.startswith('/-', i): depth = 1; i += 2
        elif t.startswith('--', i):
            j = t.find('\n', i); i = len(t) if j < 0 else j
        else:
            out.append(t[i]); i += 1
    return ''.join(out)

T6_ONLY = {'RUPResearch.CatalogCoverage.Cover', 'RUPResearch.CatalogCoverage.cover_minimal'}
SEM_LEAF_OLD = '''  intro C region normalized minimal
  exact cover_minimal (Cover.leaf safe) region normalized minimal'''
SEM_LEAF_NEW = '''  intro C region _ minimal
  have equal : C = A := by
    apply Finset.Subset.antisymm _ region.1
    intro l member
    simpa using region.2 l member
  exact False.elim (safe (equal ▸ minimal.1))'''

def transform(name, text):
    t = text.replace('\r\n', '\n')
    if name == 'CoverageSemantics':
        assert t.count(SEM_LEAF_OLD) == 1
        t = t.replace(SEM_LEAF_OLD, SEM_LEAF_NEW)
    if name == 'Final':
        k = t.index('\ntheorem PEqualNP.Outside.L_pcx_726 :')
        t = t[:k] + '\n'
    t = strip_comments(t)
    lines = []
    for l in t.split('\n'):
        if l.startswith('import ') or l.startswith('#print'): continue
        if name in REL:
            l = l.replace('namespace PEqualNP.Outside.L_meta_9208', 'namespace L_meta_9208')
            l = l.replace('end PEqualNP.Outside.L_meta_9208', 'end L_meta_9208')
            if l.startswith('open '):
                l = re.sub(r'(?<![\w.])PEqualNP\.Outside\.L_meta_9208(?![\w.])', f'{TASK}.L_meta_9208', l)
        else:
            if l.strip() in (f'namespace {TASK}', f'end {TASK}'): continue
        lines.append(l.rstrip())
    body = '\n'.join(lines)
    if name not in REL:
        body = f'section {name}\n' + body.strip('\n') + f'\nend {name}\n'
    return body

DECL = re.compile(r'^(?:@\[[^\]]*\] )?(?:(?:noncomputable|private|protected) )*(theorem|lemma|def|abbrev|inductive|structure|instance)\s+([^\s(:{\[]+)')
def commands(body):
    """Split into top-level commands: (kind, text, fullname or None)."""
    cmds, cur = [], []
    for l in body.split('\n'):
        if l and not l[0].isspace() and cur:
            cmds.append('\n'.join(cur)); cur = []
        cur.append(l)
    if cur: cmds.append('\n'.join(cur))
    out, ns = [], []
    for c in cmds:
        first = c.split('\n', 1)[0]
        m = DECL.match(first)
        if first.startswith('namespace '): ns.append(first.split()[1]); out.append(('scope', c, None))
        elif first.startswith('section'): ns.append(None); out.append(('scope', c, None))
        elif first.startswith('end'): ns.pop(); out.append(('scope', c, None))
        elif m:
            full = '.'.join([x for x in ns if x] + [m.group(2)])
            out.append(('decl', c, full))
        else: out.append(('other', c, None))
    return out

def main():
    prune = '--no-prune' not in sys.argv
    parts = [(n, commands(transform(n, src(n).read_text(encoding='utf-8')))) for n in REL + MINE]
    # Modular names (for matching closure.txt): release names as in the release, ours under TASK.
    def modname(n, full):
        if n in REL: return full.replace('L_meta_9208', 'PEqualNP.Outside.L_meta_9208', 1) if full.startswith('L_meta_9208') else full
        return f'{TASK}.{full}'
    decls = [(n, i, modname(n, full)) for n, cs in parts for i, (k, c, full) in enumerate(cs) if k == 'decl']
    keep = {(n, i) for n, i, _ in decls}
    closure_info = None
    if prune:
        clos = set(l.split()[1] for l in (WS / 'submission/closure.txt').read_text().split('\n') if l.strip())
        names = sorted({d for _, _, d in decls}, key=len, reverse=True)
        def owner(c):
            for d in names:
                if c == d or c.startswith(d + '.'): return d
        owned = {owner(c) for c in clos} - {None} - T6_ONLY
        keep = {(n, i) for n, i, d in decls if d in owned}
        last = {}
        for n, i, d in decls: last.setdefault(d.split('.')[-1], set()).add((n, i))
        text = {(n, i): c for n, cs in parts for i, (k, c, f) in enumerate(cs)}
        changed = True
        while changed:
            changed = False
            toks = set()
            for key in keep: toks |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_'!?]*", text[key]))
            for tk in toks:
                for key in last.get(tk, ()):
                    if key not in keep: keep.add(key); changed = True
        closure_info = {'closure_constants': len(clos), 'declarations_total': len(decls), 'declarations_kept': len(keep),
                        'dropped': sorted(d for n, i, d in decls if (n, i) not in keep)}
    # Statement and final theorem.
    stmt = (WS / 'submission/statement.txt').read_text(encoding='utf-8').strip('\n')
    pieces = []
    final_thm = None
    for n, cs in parts:
        chunk = []
        for i, (k, c, f) in enumerate(cs):
            if n == 'Final' and k == 'decl' and f == TASK.split('.')[-1] and False: pass
            if k == 'decl' and (n, i) not in keep: continue
            chunk.append(c.rstrip('\n'))
        pieces.append(f'-- part: {n}\n' + '\n'.join(x for x in chunk if x.strip() != '') + '\n')
    body = '\n'.join(pieces)
    # Final.lean ends with the top-level theorem after `end Final`: move it out of the block.
    header = '\n'.join([
        'import Mathlib.Tactic',
        'import PEqualNP.Defs',
        '',
        '-- L-pcx-726: no RUP clause-learning run of length at most 7 refutes PHP(5,4).',
        '-- Assembled deterministically from a modular development; see the PR description.',
        '-- Inherited from the v1.0.0 release (credits there): robustness theory of',
        '-- L_meta_9208 (maximedelboo, PR 14596), coverage semantics, symmetry and orbit',
        '-- arguments, and the reduction AuditGlue; contributors of the release include',
        '-- Mizuho T., GPT/Codex and Claude, building on PequalNP definitions.',
        '-- New in this compression study (AI-derived, by Claude): Lemma R-cores, the',
        '-- mask-based witness checkers and enumeration, and the compact verifier for the',
        '-- released coverage DAG with its encoded certificate.',
        '',
        f'namespace {TASK}',
        '',
    ])
    final = f'end {TASK}\n\ntheorem {TASK} : {stmt} := by\n  exact {TASK}.php54_ge8_compact\n'
    text = header + body.rstrip('\n') + '\n\n' + final
    text = re.sub(r'\n{3,}', '\n\n', text)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_bytes(text.encode('utf-8'))
    man = {'candidate': OUT.name, 'bytes': len(text.encode('utf-8')),
           'sha256': hashlib.sha256(text.encode('utf-8')).hexdigest(),
           'inputs': {n: hashlib.sha256(src(n).read_bytes()).hexdigest() for n in REL + MINE},
           'statement_sha256': hashlib.sha256((WS / 'submission/statement.txt').read_bytes()).hexdigest(),
           'statement': stmt, 'prune': prune, 'closure': closure_info,
           'transformations': ['T1 imports', 'T2 comments', 'T3 #print', 'T4 nest inherited namespaces',
                               'T5 own sections', 'T6 sem_leaf direct proof', 'T7 closure pruning' if prune else 'T7 off']}
    OUT.with_suffix('.manifest.json').write_text(json.dumps(man, indent=1))
    print(json.dumps({k: v for k, v in man.items() if k not in ('inputs', 'closure')}, indent=1))
    if closure_info: print('kept', closure_info['declarations_kept'], 'of', closure_info['declarations_total'])

if __name__ == '__main__':
    main()
