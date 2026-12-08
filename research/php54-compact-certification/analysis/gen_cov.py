"""Generate lean/CovMain.lean: the released coverage DAG as a compact hybrid certificate
checked by the generic verifier (lean/CovGeneric.lean) with the PHP(5,4) instance
(lean/CovPHP.lean).

Input: analysis/cov_nodes.json (from cov_extract.py; read-only parse of the frozen
release). Nothing is searched: the DAG, symmetry edges, catalog hits and UP traces are
the released ones, re-encoded. Python is a build tool only (encoding + an exact mirror
of the Lean Bool checker, used as a prediction). Deterministic.

Usage: python -B gen_cov.py [LIMIT=600]     (max nodes per kernel chunk)
       python -B gen_cov.py probe K         (lean/CovProbe.lean: first K chunks only)
"""
import collections, hashlib, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'lean' / 'php54'
J = json.loads((HERE / 'cov_nodes.json').read_text())
S, NODES = J['summary'], {int(k): v for k, v in J['nodes'].items()}
GL, REPS = [tuple(x) for x in S['GL']], [tuple(x) for x in S['reps_masks']]
n, M = 20, (1 << 20) - 1
CR, F = 16, 32

# ---------------- encoding tables ----------------
def pcode(fp): return sum((4 * v) << (5 * i) for i, v in enumerate(fp))
def hcode(fh): return sum(v << (2 * i) for i, v in enumerate(fh))
uses = collections.Counter()
for r in NODES.values():
    if r['kind'] == 'split':
        for e in r['edges']: uses[('p', pcode(e['fp']))] += 1; uses[('h', hcode(e['fh']))] += 1
    elif r['kind'] == 'subhit':
        uses[('p', pcode(r['fp']))] += 1; uses[('h', hcode(r['fh']))] += 1
PT = [c for (k, c), _ in sorted(uses.items(), key=lambda kv: (-kv[1], kv[0])) if k == 'p']
HT = [c for (k, c), _ in sorted(uses.items(), key=lambda kv: (-kv[1], kv[0])) if k == 'h']
assert len(PT) <= 120 and len(HT) <= 24
SR = 120 * 24
def symcode(fp, fh): return PT.index(pcode(fp)) + 120 * HT.index(hcode(fh))

indeg = collections.Counter(e['child'] for r in NODES.values() if r['kind'] == 'split' for e in r['edges'])
root = S['root']
shared = sorted(i for i in NODES if indeg[i] > 1 or i == root)
pos = {i: j for j, i in enumerate(shared)}
TR = len(shared)
def key(st): return st[0] | st[1] << 20 | st[2] << 40
TBL = [key(NODES[i]['state']) for i in shared]
BLOCKS = [TBL[i:i + 32] for i in range(0, len(TBL), 32)]

def record(i):
    r = NODES[i]
    if r['kind'] == 'split':
        flags, E = 0, 0
        for k, e in reversed(list(enumerate(r['edges']))):
            c = symcode(e['fp'], e['fh'])
            if indeg[e['child']] > 1:
                flags |= 1 << k
                E = c + SR * (pos[e['child']] + TR * E)
            else:
                E = c + SR * E
        return 4 * (r['var'] + 32 * (flags + 8 * E))
    if r['kind'] == 'subhit':
        return 1 + 4 * (r['rep'] + CR * symcode(r['fp'], r['fh']))
    if r['kind'] == 'redundant':
        T = 0
        for ci, bw, sw in reversed(r['steps']):
            T = T * 4096 + (ci * 64 + sw * 32 + bw) + 1
        return 2 + 4 * (r['bit'] + 32 * r['sign'] + 64 * T)
    return 3

def tree(i, out):
    out.append(record(i))
    if NODES[i]['kind'] == 'split':
        for e in NODES[i]['edges']:
            if indeg[e['child']] <= 1: tree(e['child'], out)
    return out

STREAMS = [tree(i, []) for i in shared]        # one inline tree per table entry

# ---------------- exact mirror of the Lean checker ----------------
def nth(l, i): return l[i] if 0 <= i < len(l) else None
def pmA(tgt, m):
    acc = 0
    for t in tgt:
        if m == 0: break
        if m & 1: acc |= 1 << t
        m >>= 1
    return acc
def tgtOf(pc, hc): return [((pc >> (5 * p)) & 31) + ((hc >> (2 * h)) & 3) for p in range(5) for h in range(4)]
def sym(c):
    pc, hc = nth(PT, c % 120), nth(HT, c // 120)
    return None if pc is None or hc is None else tgtOf(pc, hc)
def actS(t, s): return (pmA(t, s[0]), pmA(t, s[1]), pmA(t, s[2]))
def unpack(k): return (k & M, (k >> 20) & M, k >> 40)
def bsub(a, b): return a & b == a
def freeM(d, u): return d ^ (d & u)
def stepU(t, U):
    c = nth(GL, t // 64)
    if c is None: return None
    b = t % 32; bb = 1 << b
    if t >> 5 & 1:
        return (U[0] | bb, U[1]) if (c[0] >> b & 1 and bsub(freeM(c[0], bb), U[1]) and bsub(c[1], U[0])) else None
    return (U[0], U[1] | bb) if (c[1] >> b & 1 and bsub(c[0], U[1]) and bsub(freeM(c[1], bb), U[0])) else None
def runTr(f, x, U):
    while True:
        if x == 0: return U
        if f == 0: return None
        U = stepU(max(x % 4096 - 1, 0), U)
        if U is None: return None
        x //= 4096; f -= 1
def redB(s, x):
    b = x % 32; bb = 1 << b
    if x >> 5 & 1:
        if not (b < n and s[0] >> b & 1): return False
        U = runTr(16, x // 64, (s[1], freeM(s[0], bb)))
        return U is not None and bool(U[1] >> b & 1)
    if not (b < n and s[1] >> b & 1): return False
    U = runTr(16, x // 64, (freeM(s[1], bb), s[0]))
    return U is not None and bool(U[0] >> b & 1)
def subB(s, x):
    m, t = nth(REPS, x % CR), sym(x // CR)
    return m is not None and t is not None and bsub(pmA(t, m[0]), s[0]) and bsub(pmA(t, m[1]), s[1])
def passF(f, U):
    from gen_phpbase import passF as pf
    return pf(f, U)
def leafOK(s):
    from gen_phpbase import rob0F
    A = (s[1], s[0])
    return s[2] == 0 and rob0F(A, passF(2, A))
def edgeOf(fl, x):
    if fl: return (x % SR, (x // SR) % TR), (x // SR) // TR
    return (x % SR, None), x // SR
def edgeC(rec, j, e, s, rs):
    t = sym(e[0])
    if t is None: return None
    if e[1] is None: return rec(actS(t, s), rs)
    if not e[1] < j: return None
    k = lookT(e[1])
    return rs if k is not None and unpack(k) == actS(t, s) else None
def chk(f, j, s, rs, p):                       # rs: list, p: read position (functional mirror)
    if f == 0 or p >= len(rs): return None
    r = rs[p]; p += 1
    k, x = r % 4, r // 4
    if k == 0:
        b = x % 32
        if not b < n: return None
        bb = 1 << b; R2 = freeM(s[2], bb); Y = r // 128
        e0 = edgeOf(Y & 1, r // 1024); e1 = edgeOf(Y >> 1 & 1, e0[1]); e2 = edgeOf(Y >> 2 & 1, e1[1])
        rec = lambda t, q: chk(f - 1, j, t, rs, q)
        p = edgeC(rec, j, e0[0], (s[0], s[1], R2), p)
        if p is None: return None
        p = edgeC(rec, j, e1[0], (s[0], s[1] | bb, R2), p)
        if p is None: return None
        return edgeC(rec, j, e2[0], (s[0] | bb, s[1], R2), p)
    if k == 1: return p if subB(s, x) else None
    if k == 2: return p if redB(s, x) else None
    return p if leafOK(s) else None
def lookT(i):
    b = nth(BLOCKS, i // 32)
    return None if b is None else nth(b, i % 32)
def chkSeg(c, j, seg):
    p = 0
    for jj in range(j, j + c):
        k = lookT(jj)
        if k is None: return False
        p = chk(F, jj, unpack(k), seg, p)
        if p is None: return False
    return p == len(seg)

# ---------------- chunks ----------------
def chunks(limit):
    out, cur, cnt = [], [], 0
    for j, st in enumerate(STREAMS):
        if cur and cnt + len(st) > limit:
            out.append(cur); cur, cnt = [], 0
        cur.append(j); cnt += len(st)
    out.append(cur)
    return out

def lst(xs, per=12):
    rows = [','.join(map(str, xs[i:i + per])) for i in range(0, len(xs), per)]
    return '[' + ',\n  '.join(rows) + ']'

def main():
    one = len(sys.argv) > 1 and sys.argv[1] == 'one'          # one C LIMIT: chunk C alone, conditional form
    probe = one or (len(sys.argv) > 1 and sys.argv[1] == 'probe')
    LIMIT = (int(sys.argv[3]) if len(sys.argv) > 3 else 600) if probe else (int(sys.argv[1]) if len(sys.argv) > 1 else 600)
    CH = chunks(LIMIT)
    ok = all(chkSeg(len(ch), ch[0], [r for j in ch for r in STREAMS[j]]) for ch in CH)
    if one:
        c1 = int(sys.argv[2])
        print('chunk', c1, 'entries', len(CH[c1]), 'records', sum(len(STREAMS[j]) for j in CH[c1]))
    elif probe: CH = CH[:int(sys.argv[2])]
    total_records = sum(len(s) for s in STREAMS)
    body = []
    body.append(f'def covPT : List ℕ := {lst(PT, 16)}\n\ndef covHT : List ℕ := {lst(HT, 24)}\n')
    body.append('theorem covPT_ok : ∀ pc ∈ covPT, (∀ i : Fin 5, fpc pc i % 4 = 0 ∧ fpc pc i / 4 < 5) ∧\n'
                '    ∀ i j : Fin 5, fpc pc i = fpc pc j → i = j := by decide +kernel\n')
    body.append('theorem covHT_ok : ∀ hc ∈ covHT, (∀ i : Fin 4, fhc hc i < 4) ∧\n'
                '    ∀ i j : Fin 4, fhc hc i = fhc hc j → i = j := by decide +kernel\n')
    body.append(f'/-- Shared node states `P + 2^20·N + 2^40·R` ({TR} entries, root last). -/\n'
                'def covTbl : List (List ℕ) :=\n  [' + ',\n   '.join(lst(b, 8).replace('\n  ', '\n    ') for b in BLOCKS) + ']\n')
    body.append(f'def covSp : CovSpec := spec54 covPT covHT {TR} covTbl\n')
    body.append('theorem covOK : CovOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 :=\n'
                '  ok54 covPT covHT _ _ covPT_ok covHT_ok\n')
    prev = 'tbl_zero'
    if one:
        c1 = int(sys.argv[2]); ch = CH[c1]
        seg = [r for j in ch for r in STREAMS[j]]
        body.append(f'def covS{c1} : List ℕ := {lst(seg, 8)}\n')
        body.append(f'theorem covT{c1} (h : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 {ch[0]}) :\n'
                    f'    TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 {ch[-1] + 1} :=\n'
                    f'  seg_sound covOK {F} {len(ch)} {ch[0]} covS{c1} h (by decide +kernel)\n')
        CH = [ch]
    for c, ch in enumerate([] if one else CH):
        seg = [r for j in ch for r in STREAMS[j]]
        body.append(f'def covS{c} : List ℕ := {lst(seg, 8)}\n')
        body.append(f'theorem covT{c} : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 {ch[-1] + 1} :=\n'
                    f'  seg_sound covOK {F} {len(ch)} {ch[0]} covS{c} {prev} (by decide +kernel)\n')
        prev = f'covT{c}'
    if not probe:
        body.append(f'''/-- Same statement as the release's `KernelCoverage.php54_catalog_cover`. -/
theorem php54_catalog_cover_compact : ∀ C, IsRUP (PHP 5 4) C →
    (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps, M ⊆ C :=
  cov_catalog covOK {prev} (by decide : {TR - 1} < {TR}) (rfl : covSp.lookT {TR - 1} = some {TBL[-1]}) rfl
''')
    sizes = [sum(len(STREAMS[j]) for j in ch) for ch in CH]
    hdr = f'''import CovPHP

/-!
GENERATED by analysis/gen_cov.py (LIMIT={LIMIT}). Do not edit by hand.
Independent study (Claude), 2026-12-03. The released coverage DAG of the v1.0.0
lower-eight proof (5,378 `Sem` nodes, frozen sources), re-encoded as a hybrid certificate:
{TR} shared node states, {total_records} node records in {len(CH)} kernel chunks (max {max(sizes, default=0)}
records), {len(PT)} pigeon / {len(HT)} hole permutations. Python mirror prediction: {'all chunks accepted' if ok else 'REJECTED'}.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

'''
    out = LEAN / ('CovProbe.lean' if probe else 'CovMain.lean')
    out.write_text(hdr + '\n'.join(body) + '\nend PEqualNP.Outside.L_pcx_726\n', encoding='utf-8')
    data_digits = sum(len(str(x)) for s in STREAMS for x in s) + sum(len(str(x)) for x in TBL)
    print(json.dumps({'mirror_ok': ok, 'shared': TR, 'records': total_records, 'chunks': len(CH), 'max_chunk': max(sizes, default=0),
                      'PT': len(PT), 'HT': len(HT), 'data_digits': data_digits,
                      'record_digits': sum(len(str(x)) for s in STREAMS for x in s), 'table_digits': sum(len(str(x)) for x in TBL),
                      'file': str(out.name), 'bytes': out.stat().st_size,
                      'sha256': hashlib.sha256(out.read_bytes()).hexdigest()}, indent=1))

if __name__ == '__main__':
    main()
