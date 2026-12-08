"""Read-only size breakdown of Codex's consolidated candidate (E1).

Reads the candidate file; writes analysis/size_breakdown.json only.
"""
import collections, hashlib, json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
import os
CAND = Path(os.environ['RUP_CONSOLIDATION_FILE'])  # 19,028,844-byte earlier consolidation; not distributed
EXPECT = '745e8cfa907f3e71f262e9b809527ed08b9097e211aa2b4d634ce4e1317943ba'

raw = CAND.read_bytes()
assert hashlib.sha256(raw).hexdigest() == EXPECT, 'candidate changed'
text = raw.decode('utf-8')
total = len(raw)

# --- split into top-level commands (a line in column 0 starts a new command)
lines = text.split('\n')
sections = collections.Counter()      # bytes by module family
cur_mod = 'header'
blocks = []                           # (module, kind, bytes)
cur = []
def flush():
    if cur:
        blocks.append((cur_mod, ''.join(cur)))
for ln in lines:
    m = re.match(r'section Module_(\S+)', ln)
    if m:
        flush(); cur = []; cur_mod = m.group(1)
    if ln and not ln[0].isspace() and not ln.startswith('·') and cur and not cur[-1].rstrip().endswith(' in'):
        flush(); cur = []
    cur.append(ln + '\n')
flush()

def family(mod):
    return re.sub(r'\d+', '#', mod)

def kind(block):
    b = block.lstrip()
    b2 = re.sub(r'^(set_option [^\n]* in\n)+', '', b)
    if re.match(r'def [au]\d+ : Finset', b2): return 'data: assumption/witness Finset'
    if re.match(r'def p\d+_\d+ : Equiv.Perm', b2): return 'data: permutation'
    if re.match(r'def [ct]\d+ ', b2): return 'data: coverage clause/remaining list'
    if re.match(r'theorem good\d+', b2): return 'proof: base Good witness check'
    if re.match(r'theorem r\d+ ', b2): return 'proof: robustness DAG node'
    if re.match(r'theorem n\d+ ', b2): return 'proof: coverage Sem node'
    if re.match(r'(theorem|lemma)', b2): return 'proof: other theorem'
    if re.match(r'(def|abbrev|instance|inductive|structure)', b2): return 'definition: other'
    if re.match(r'(section|end|namespace|open|variable)', b2): return 'scaffolding'
    return 'other'

by_kind = collections.Counter(); n_kind = collections.Counter()
by_fam = collections.Counter()
for mod, b in blocks:
    k = kind(b); nb = len(b.encode())
    by_kind[k] += nb; n_kind[k] += 1; by_fam[family(mod)] += nb

# --- token-level overheads (overlapping measures; reported separately)
def bytes_of(pattern):
    return sum(len(m.group(0).encode()) for m in re.finditer(pattern, text))
over = {
  'set_option ... in lines': bytes_of(r'set_option [^\n]* in\n'),
  '"(by decide +kernel)" text': bytes_of(r'\(by decide \+kernel\)'),
  'literal tuples ((p,h),b)': bytes_of(r'\(\(\d,\d\),(?:true|false)\)'),
  'type ascriptions Finset/Set (Literal (Fin 5 × Fin 4))': bytes_of(r'(?:Finset|Set) \(Literal \(Fin 5 × Fin 4\)\)'),
  'RobS (insert first (PHP 5 4)) heads': bytes_of(r'RobS \(insert first \(PHP 5 4\)\)'),
  'qualified RUPResearch.KernelBase. refs': bytes_of(r'RUPResearch\.KernelBase\.'),
  'leading indentation': bytes_of(r'(?m)^[ \t]+'),
  'branch_weaken calls (whole line)': bytes_of(r'(?m)^ *· exact Or\.in[lr] \(branch_weaken[^\n]*\n'),
}
dk = text.count('by decide +kernel')
# branch lines per DAG node
branch_lines = len(re.findall(r'(?m)^ *· exact Or\.in[lr]', text))
r_nodes = len(re.findall(r'(?m)^theorem r\d+ ', text))
n_nodes = len(re.findall(r'(?m)^theorem n\d+ ', text))
res = {
  'candidate_bytes': total,
  'by_kind': {k: {'bytes': v, 'pct': round(100*v/total, 2), 'count': n_kind[k]} for k, v in by_kind.most_common()},
  'by_module_family': {k: {'bytes': v, 'pct': round(100*v/total, 2)} for k, v in by_fam.most_common(25)},
  'overlapping_token_overheads': {k: {'bytes': v, 'pct': round(100*v/total, 2)} for k, v in over.items()},
  'counts': {'decide_kernel': dk, 'robustness_dag_nodes': r_nodes, 'coverage_sem_nodes': n_nodes,
             'branch_lines': branch_lines},
}
(HERE/'size_breakdown.json').write_text(json.dumps(res, indent=1))
print(json.dumps(res, indent=1))
