"""Read-only extraction of the released coverage DAG into mask form (Step 3).

Parses every `Sem` node of the frozen v1.0.0 coverage proof (KernelCoverageNode*.lean,
KernelCoverageData.lean), converts clauses / remaining lists / permutations / UP traces
to bit masks (variable (p,h) -> bit 4p+h), and re-checks in Python every local fact the
Lean verifier will check (prediction only, NOT evidence). Nothing is searched; the DAG,
its symmetry edges, catalog hits and traces are exactly the released ones.

Writes analysis/cov_nodes.json. Deterministic.
"""
import json, os, re, collections
from pathlib import Path
from gen_phpbase import M20, ROWS, unitRows, colsProp, passF, rob0F

HERE = Path(__file__).resolve().parent
from _paths import release_dir
SRC = release_dir()

LIT = re.compile(r'\(\((\d),(\d)\),(true|false)\)')
def lits(s): return [((int(p), int(h)), b == 'true') for p, h, b in LIT.findall(s)]
def bit(v): return 1 << (4 * v[0] + v[1])
def masks(ls):
    P = N = 0
    for v, b in ls:
        if b: P |= bit(v)
        else: N |= bit(v)
    return P, N
def perm_of(name):                       # p5_01234 / p4_0123: toFun images
    return [int(c) for c in name.split('_')[1]]

def act_mask(fp, fh, m):
    out = 0
    for p in range(5):
        for h in range(4):
            if m >> (4 * p + h) & 1: out |= 1 << (4 * fp[p] + fh[h])
    return out

# GL: the 45 PHP clauses as masks, in a fixed order (rows, then collisions i<r, hole j)
GL = list(ROWS) + [(0, (1 << (4 * i + j)) | (1 << (4 * r + j))) for i in range(5) for r in range(i + 1, 5) for j in range(4)]

def main():
    text = ''.join((SRC / f).read_text(encoding='utf-8') for f in sorted(os.listdir(SRC)) if f.startswith('KernelCoverageNode'))
    data = (SRC / 'KernelCoverageData.lean').read_text(encoding='utf-8')
    reps_line = re.search(r'(?m)^def reps : Finset \(Clause \(Fin 5 × Fin 4\)\) := .*$', data).group(0)
    reps = [masks(lits(s)) for s in re.findall(r'\{\(\(.*?\}', reps_line[reps_line.index(':= {') + 4:])]
    assert len(reps) == 11, len(reps)

    clauses = {int(i): masks(lits(s)) for i, s in re.findall(r'(?m)^def c(\d+) : Clause \(Fin 5 × Fin 4\) := (.*)$', text)}
    remain = {int(i): [(int(p), int(h)) for p, h in re.findall(r'\((\d),(\d)\)', s)]
              for i, s in re.findall(r'(?m)^def t(\d+) : List \(Fin 5 × Fin 4\) := (.*)$', text)}
    nodes = {}
    for m in re.finditer(r'(?ms)^theorem n(\d+) : Sem [^\n]*:= by\n(.*?)(?=^(?:theorem|def) |\Z)', text):
        i, body = int(m.group(1)), m.group(2)
        if 'sem_split' in body:
            edges = re.findall(r'sem_grid_rename reps (p5_\d+) (p4_\d+) \(by decide \+kernel\) \(by decide \+kernel\) n(\d+)', body)
            assert len(edges) == 3
            nodes[i] = {'kind': 'split', 'edges': [(perm_of(a), perm_of(b), int(c)) for a, b, c in edges]}
        elif 'sem_subhit' in body:
            r = re.search(r'exact ⟨(\{.*?\}), by decide \+kernel, (p5_\d+), (p4_\d+)', body)
            nodes[i] = {'kind': 'subhit', 'rep': reps.index(masks(lits(r.group(1)))),
                        'fp': perm_of(r.group(2)), 'fh': perm_of(r.group(3))}
        elif 'sem_redundant' in body:
            l = lits(re.search(r'\(l := (\(\(\d,\d\),(?:true|false)\))\)', body).group(1))[0]
            tr = re.search(r'php_redundant_trace c\d+ \S+ \[(.*?)\] \(by', body).group(1)
            steps = [(masks(lits(c)), lits(x)[0]) for c, x in re.findall(r'\((\{.*?\}),(\(\(\d,\d\),(?:true|false)\))\)', tr)]
            nodes[i] = {'kind': 'redundant', 'lit': l, 'steps': steps}
        elif 'sem_leaf' in body:
            nodes[i] = {'kind': 'leaf'}
        else:
            raise ValueError(i)
    N = len(nodes); root = N - 1
    state = {i: (clauses[i][0], clauses[i][1], sum(bit(v) for v in remain[i])) for i in nodes}

    # ---- Python re-check of every local fact (prediction for the Lean verifier)
    bad = collections.Counter()
    out = {}
    for i, nd in nodes.items():
        P, Nn, R = state[i]
        rec = {'kind': nd['kind'], 'state': [P, Nn, R]}
        if nd['kind'] == 'split':
            v = remain[i][0]; b = 4 * v[0] + v[1]
            Rr = R & ~(1 << b)
            if sum(bit(x) for x in remain[i][1:]) != Rr or len(set(remain[i])) != len(remain[i]): bad['split_rest'] += 1
            pres = [(P, Nn, Rr), (P, Nn | (1 << b), Rr), (P | (1 << b), Nn, Rr)]
            rec['var'] = b; rec['edges'] = []
            for (fp, fh, c), pre in zip(nd['edges'], pres):
                t = tuple(act_mask(fp, fh, x) for x in pre)
                if t != state[c]: bad['edge_state'] += 1
                if c >= i: bad['edge_order'] += 1
                rec['edges'].append({'fp': fp, 'fh': fh, 'child': c})
        elif nd['kind'] == 'subhit':
            mP, mN = reps[nd['rep']]
            a, bb = act_mask(nd['fp'], nd['fh'], mP), act_mask(nd['fp'], nd['fh'], mN)
            if a & P != a or bb & Nn != bb: bad['subhit'] += 1
            rec.update(rep=nd['rep'], fp=nd['fp'], fh=nd['fh'])
        elif nd['kind'] == 'redundant':
            (v, s) = nd['lit']; b = 4 * v[0] + v[1]
            if not ((P if s else Nn) >> b & 1): bad['red_member'] += 1
            Pe, Ne = (P & ~(1 << b), Nn) if s else (P, Nn & ~(1 << b))
            U = (Ne, Pe)                                   # negLit '' (A.erase l)
            st = []
            for (cm, (w, sw)) in nd['steps']:
                ci = GL.index(cm); bw = 4 * w[0] + w[1]
                c1, c2 = cm
                if not ((c1 if sw else c2) >> bw & 1): bad['step_lit'] += 1
                o1 = c1 & ~(1 << bw) if sw else c1
                o2 = c2 if sw else c2 & ~(1 << bw)
                if o1 & U[1] != o1 or o2 & U[0] != o2: bad['step_unit'] += 1
                U = (U[0] | (1 << bw), U[1]) if sw else (U[0], U[1] | (1 << bw))
                st.append([ci, bw, int(sw)])
            if not ((U[1] if s else U[0]) >> b & 1): bad['red_target'] += 1
            rec.update(bit=b, sign=int(s), steps=st)
        else:
            if R != 0: bad['leaf_R'] += 1
            M = (Nn, P)                                     # negLit '' A
            k = next((k for k in range(0, 9) if rob0F(M, passF(k, M))), None)
            if k is None: bad['leaf_witness'] += 1
            rec['rounds'] = k
        out[i] = rec
    indeg = collections.Counter(e['child'] for r in out.values() if r['kind'] == 'split' for e in r['edges'])
    res = {'nodes': N, 'root': root, 'root_state': list(state[root]), 'reps_masks': reps, 'GL': GL,
           'bad': dict(bad), 'kinds': dict(collections.Counter(r['kind'] for r in out.values())),
           'leaf_rounds': dict(collections.Counter(r['rounds'] for r in out.values() if r['kind'] == 'leaf')),
           'shared': sum(1 for i in out if indeg[i] > 1), 'unreferenced_nonroot': sum(1 for i in out if indeg[i] == 0 and i != root),
           'reps_line': reps_line}
    (HERE / 'cov_nodes.json').write_text(json.dumps({'summary': res, 'nodes': {str(i): out[i] for i in sorted(out)}}))
    print(json.dumps({k: v for k, v in res.items() if k not in ('GL', 'reps_line')}, indent=1))

if __name__ == '__main__':
    main()
