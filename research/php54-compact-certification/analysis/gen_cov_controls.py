"""Generate lean/ControlsCov.lean: positive and negative controls for the coverage
verifier. Every control is a conditional chunk check `TblOK j -> TblOK (j+c)` on real
certificate data, unmodified (positive, must pass) or mutated (negative, must be
REJECTED by the kernel: `decide` reports the Bool check false). The Python mirror's
prediction is recorded for each control. Deterministic.

Usage: python -B gen_cov_controls.py
"""
import json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_cov as g

LEAN = g.HERE.parent / 'lean' / 'tests'
SPEC = '(PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54'

def dec_split(r):
    b, Y = (r // 4) % 32, r // 128
    fl, E = Y % 8, r // 1024
    edges = []
    for k in range(3):
        c = E % g.SR; E //= g.SR
        ref = None
        if fl >> k & 1:
            ref = E % g.TR; E //= g.TR
        edges.append([c, ref])
    return b, edges
def enc_split(b, edges):
    fl, E = 0, 0
    for k, (c, ref) in reversed(list(enumerate(edges))):
        if ref is not None:
            fl |= 1 << k; E = c + g.SR * (ref + g.TR * E)
        else:
            E = c + g.SR * E
    return 4 * (b + 32 * (fl + 8 * E))

def mirror(j, seg, c=1, blocks=None):
    old = g.BLOCKS
    if blocks is not None: g.BLOCKS = blocks
    try: return g.chkSeg(c, j, seg)
    finally: g.BLOCKS = old

def first(pred):
    for j, st in enumerate(g.STREAMS):
        if 50 <= j and len(st) <= 12 and pred(j, st): return j
    raise ValueError('no entry')

controls = []   # (name, expected_pass, j, c, seg, description, spec_name)
def add(name, exp, j, seg, desc, c=1, spec='covSp', blocks=None):
    pred = mirror(j, seg, c, blocks)
    assert pred == exp, (name, pred)
    controls.append((name, exp, j, c, seg, desc, spec, pred))

# -- entry with a split record that has a shared reference
jS = first(lambda j, st: any(r % 4 == 0 and any(e[1] is not None for e in dec_split(r)[1]) for r in st))
stS = g.STREAMS[jS]; iS = next(i for i, r in enumerate(stS) if r % 4 == 0 and any(e[1] is not None for e in dec_split(r)[1]))
bS, edS = dec_split(stS[iS]); kS = next(k for k, e in enumerate(edS) if e[1] is not None)
def with_edge(c=None, ref=None, b=None):
    ed = [list(e) for e in edS]
    if c is not None: ed[kS][0] = c
    if ref is not None: ed[kS][1] = ref
    seg = list(stS); seg[iS] = enc_split(bS if b is None else b, ed); return seg
add('pos_split', True, jS, stS, 'unmodified entry with a shared reference')
add('neg_self_ref', False, jS, with_edge(ref=jS), 'shared reference to the entry itself (cyclic justification)')
add('neg_forward_ref', False, jS, with_edge(ref=jS + 3), 'shared reference to a later, not yet established entry')
wrong = next(i for i in range(jS) if i != edS[kS][1] and g.TBL[i] != g.TBL[edS[kS][1]])
add('neg_wrong_ref', False, jS, with_edge(ref=wrong), 'shared reference to an earlier entry with a different state')
c0 = edS[kS][0]
alt = next(c for c in range(g.SR) if c != c0 and g.sym(c) is not None and not mirror(jS, with_edge(c=c)))
add('neg_wrong_symmetry', False, jS, with_edge(c=alt), 'valid grid permutation, but not the one mapping the parent to the child')
add('neg_symmetry_out_of_table', False, jS, with_edge(c=100), 'symmetry code outside the permutation table')
bad_b = next(b for b in range(20) if b != bS and not mirror(jS, with_edge(b=b)))
add('neg_split_variable', False, jS, with_edge(b=bad_b), 'split on a different variable than certified')

# -- catalog hit
jH = first(lambda j, st: len(st) == 1 and st[0] % 4 == 1)
rH = g.STREAMS[jH][0]; xH = rH // 4
add('pos_subhit', True, jH, [rH], 'unmodified catalog hit')
repalt = next(r for r in range(11) if r != xH % 16 and not mirror(jH, [1 + 4 * (r + 16 * (xH // 16))]))
add('neg_subhit_rep', False, jH, [1 + 4 * (repalt + 16 * (xH // 16))], 'catalog hit naming a representative not contained in the clause')
add('neg_subhit_out_of_catalog', False, jH, [1 + 4 * (13 + 16 * (xH // 16))], 'catalog index outside the catalog')

# -- redundancy
jR = first(lambda j, st: len(st) == 1 and st[0] % 4 == 2 and (st[0] // 4) // 64 >= 4096)
rR = g.STREAMS[jR][0]; xR = rR // 4; T = xR // 64
add('pos_redundant', True, jR, [rR], 'unmodified redundancy record with its UP trace')
step0 = T % 4096 - 1
Tbad = next(T - (step0 + 1) + (s + 1) for s in range(4095) if s != step0 and not mirror(jR, [2 + 4 * (xR % 64 + 64 * (T - (step0 + 1) + (s + 1)))]))
add('neg_trace_step', False, jR, [2 + 4 * (xR % 64 + 64 * Tbad)], 'UP trace with a corrupted first step')
add('neg_trace_dropped', False, jR, [2 + 4 * (xR % 64)], 'redundancy claimed without a UP trace')

# -- leaf
jL = first(lambda j, st: len(st) == 1 and st[0] % 4 in (1, 2) and g.unpack(g.TBL[j])[2] == 0)
add('neg_leaf_on_rup_clause', False, jL, [3], 'leaf (non-RUP) claimed for a clause that is RUP / hits the catalog (remaining set empty)')
jL2 = first(lambda j, st: len(st) == 1 and st[0] % 4 == 1 and g.unpack(g.TBL[j])[2] != 0)
add('neg_leaf_with_remaining', False, jL2, [3], 'leaf claimed while variables remain')
jP = first(lambda j, st: len(st) == 1 and st[0] == 3)
add('pos_leaf', True, jP, [3], 'unmodified leaf (witness recomputed by the trusted checker)')

# -- corrupted data / incomplete coverage
jM = first(lambda j, st: len(st) >= 3)
stM = g.STREAMS[jM]
add('pos_multi', True, jM, stM, 'unmodified multi-record entry')
s = str(stM[0]); cor = None
for pos in range(len(s) - 1, -1, -1):
    for d in '0123456789':
        if d == s[pos] or (pos == 0 and d == '0'): continue
        cand = list(stM); cand[0] = int(s[:pos] + d + s[pos + 1:])
        if not mirror(jM, cand): cor = cand; break
    if cor: break
add('neg_corrupted_digit', False, jM, cor, 'one decimal digit of the first record changed')
add('neg_truncated', False, jM, stM[:-1], 'last record of the subtree missing (incomplete coverage)')
add('neg_extra_record', False, jM, stM + [3], 'extra trailing record (stream not consumed exactly)')
add('neg_missing_entry', False, jM, stM, 'two entries claimed, records of only one supplied', c=2)

# -- table (node state) corruption: change entry jM's stored state
blocks = [list(b) for b in g.BLOCKS]
P, N, R = g.unpack(g.TBL[jM])
badkey = (P ^ 1) | N << 20 | R << 40 if not (N & 1) else P | (N ^ 1) << 20 | R << 40
blocks[jM // 32][jM % 32] = badkey
add('neg_table_state', False, jM, stM, 'stored state of the entry altered (one literal toggled)', spec='covSpBad', blocks=blocks)

def lst(xs): return '[' + ', '.join(map(str, xs)) + ']'
tbl_bad = 'def covTblBad : List (List ℕ) :=\n  [' + ',\n   '.join(lst(b) for b in blocks) + ']\n'
out = ['''import CovMain

/-!
GENERATED by analysis/gen_cov_controls.py. Controls for the coverage verifier.
EXPECTED: every `pos_*` theorem is accepted; every `neg_*` example is REJECTED by the
kernel (`decide` evaluates the Bool check to `false`), plus `neg_perm_table` and
`neg_root`. Expected error count: ''' + str(sum(1 for c in controls if not c[1]) + 2) + '''.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

''', tbl_bad,
'def covSpBad : CovSpec := spec54 covPT covHT ' + str(g.TR) + ' covTblBad\n',
'theorem covOKBad : CovOK covSpBad ' + SPEC + ' :=\n  ok54 covPT covHT _ _ covPT_ok covHT_ok\n']
for name, exp, j, c, seg, desc, spec, pred in controls:
    ok = 'covOK' if spec == 'covSp' else 'covOKBad'
    head = f'theorem {name}' if exp else 'example'
    out.append(f'/-- {"POSITIVE" if exp else "NEGATIVE"} `{name}`: {desc}. Mirror predicts: {"accept" if pred else "reject"}. -/\n'
               f'{head} (h : TblOK {spec} {SPEC} {j}) :\n'
               f'    TblOK {spec} {SPEC} {j + c} :=\n'
               f'  seg_sound {ok} {g.F} {c} {j} {lst(seg)} h (by decide +kernel)\n')
badpc = (4 * 1) | (4 * 1) << 5 | (4 * 2) << 10 | (4 * 3) << 15 | (4 * 4) << 20
out.append(f'''/-- NEGATIVE `neg_perm_table`: a pigeon code mapping two pigeons to the same image is
not a permutation; the one-time table check rejects it. -/
example : ∀ pc ∈ [{badpc}], (∀ i : Fin 5, fpc pc i % 4 = 0 ∧ fpc pc i / 4 < 5) ∧
    ∀ i j : Fin 5, fpc pc i = fpc pc j → i = j := by decide +kernel

/-- NEGATIVE `neg_root`: the entry before the root does not have the root state
(empty clause, all variables remaining), so it cannot discharge the coverage obligation. -/
example : unpack 20 {g.TBL[-2]} = (0, 0, Nat.shiftLeft 1 20 - 1) := by decide +kernel

/-- POSITIVE `pos_root`: the last table entry is exactly the root obligation. -/
theorem pos_root : covSp.lookT {g.TR - 1} = some {g.TBL[-1]} ∧
    unpack 20 {g.TBL[-1]} = (0, 0, Nat.shiftLeft 1 20 - 1) := by decide +kernel

end PEqualNP.Outside.L_pcx_726
''')
(LEAN / 'ControlsCov.lean').write_text('\n'.join(out), encoding='utf-8')
print(json.dumps([(n, e, j, c, len(s), p) for n, e, j, c, s, d, sp, p in controls]))
print('expected errors:', sum(1 for c in controls if not c[1]) + 2)
