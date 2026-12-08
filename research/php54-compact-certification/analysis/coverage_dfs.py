"""Estimate the size of a certificate-free catalog-coverage enumeration (no symmetry).

Mirrors the released Cover/Sem semantics: DFS over variables; partial clause A
(non-tautological). Prune when: A contains an orbit member of the catalog (hit);
some literal of A is UP-implied by the negations of the rest (redundant prefix);
A is RUP and (A is in the catalog orbit or some single deletion is RUP); no
variables remain and A is not RUP. Counts nodes; bounded by a node cap.
"""
import itertools, sys, time
from simulate_fast import ROWS, COLL

G = ROWS + COLL
REPS = [  # KernelCoverage.reps (catalog representatives), as (P, N) masks
    [((4,1),False),((4,2),False),((4,3),False)],
    [((3,3),True),((4,1),False),((4,2),False)],
    [((3,3),False),((4,1),False),((4,2),False)],
    [((3,3),False),((4,0),True),((4,1),True),((4,2),True)],
    [((3,1),True),((3,2),True),((3,3),True),((4,1),True),((4,2),True),((4,3),True)],
    [((2,3),True),((3,2),True),((3,3),True),((4,1),True),((4,2),True),((4,3),True)],
    [((2,3),True),((3,2),True),((3,3),True),((4,1),False)],
    [((2,3),True),((3,2),False),((4,1),False)],
    [((2,3),False),((3,2),False),((4,1),False)],
    [((0,0),True),((0,1),True),((0,2),True),((0,3),True)],
    [((0,0),False),((1,0),False)],
]

def mask(lits):
    return (sum(1 << (4*p+h) for (p,h),b in lits if b), sum(1 << (4*p+h) for (p,h),b in lits if not b))

def orbit(lits):
    out = set()
    for ep in itertools.permutations(range(5)):
        for eh in itertools.permutations(range(4)):
            out.add(mask([((ep[p], eh[h]), b) for (p,h),b in lits]))
    return out

CAT = set().union(*(orbit(r) for r in REPS))

def closure_conflict(S):
    """UP closure over PHP of literal set S (P,N); returns (P,N) or None on conflict."""
    P, N = S
    if P & N: return None
    while True:
        P0, N0 = P, N
        for dp, dn in G:
            fp, fn = dp & ~N, dn & ~P
            if fp == 0 and fn == 0: return None
            if fn == 0 and fp & (fp-1) == 0 and not fp & P: P |= fp
            elif fp == 0 and fn & (fn-1) == 0 and not fn & N: N |= fn
        if P & N: return None
        if (P, N) == (P0, N0): return P, N

def neg(A): return (A[1], A[0])          # negation of a clause = swap polarities

def is_rup(A): return closure_conflict(neg(A)) is None

def lits_of(A):
    for v in range(20):
        if A[0] >> v & 1: yield (1 << v, 0)
        if A[1] >> v & 1: yield (0, 1 << v)

def minus(A, l): return (A[0] & ~l[0], A[1] & ~l[1])

def redundant(A):
    for l in lits_of(A):
        U = closure_conflict(neg(minus(A, l)))
        if U is None or (U[1] & l[0]) or (U[0] & l[1]):   # conflict, or negLit l derived
            return True
    return False

def hit(A):
    if A in CAT: return True
    # subset test against catalog members (members have <= 6 literals)
    return any((m[0] & ~A[0]) == 0 and (m[1] & ~A[1]) == 0 for m in CAT)

stats = {'nodes': 0, 'hit': 0, 'redundant': 0, 'rup_pruned': 0, 'leaf': 0, 'FAIL': 0}
CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000

def dfs(A, i):
    stats['nodes'] += 1
    if stats['nodes'] > CAP: raise RuntimeError('cap')
    if hit(A): stats['hit'] += 1; return
    if redundant(A): stats['redundant'] += 1; return
    if is_rup(A):
        if any(is_rup(minus(A, l)) for l in lits_of(A)): stats['rup_pruned'] += 1; return
        stats['FAIL'] += 1; return
    if i == 20: stats['leaf'] += 1; return
    dfs(A, i+1)
    dfs((A[0], A[1] | 1 << i), i+1)
    dfs((A[0] | 1 << i, A[1]), i+1)

t = time.time()
print('catalog orbit members:', len(CAT), flush=True)
try:
    dfs((0, 0), 0)
    print('complete', stats, f'{time.time()-t:.0f}s')
except RuntimeError:
    print('CAP reached', stats, f'{time.time()-t:.0f}s')
