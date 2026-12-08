"""Simulate the bit-parallel proposer + shared enumeration (exactly as in CompactLib3).

Variables v = 4p + h; U = (P, N) 20-bit masks of positive / negative literals.
Reports: leaves, passes needed, fallback count per extra clause, and whether
every leaf closure is conflict-free (i.e. whether the kernel check can pass).
"""
import itertools, sys
sys.path.insert(0, __file__.rsplit('\\', 1)[0] if '\\' in __file__ else '.')
from rob_model import REMAINING

M20 = (1 << 20) - 1
ROWS = [(15 << (4 * p), 0) for p in range(5)]
COLL = [(0, (1 << (4*i+j)) | (1 << (4*r+j))) for i in range(5) for r in range(5) for j in range(4) if i < r]
EXTRA = {}
for name in ['L1', 'D2', 'D3', 'D4', 'D5', 'D6', 'D7', 'D8', 'D9']:
    lits = REMAINING[name]
    EXTRA[name] = (sum(1 << (4*p+h) for (p, h), b in lits if b), sum(1 << (4*p+h) for (p, h), b in lits if not b))


def free(d, u):
    return d ^ (d & u)


def unit(clauses, U):
    P, N = U
    for dp, dn in clauses:
        fp, fn = free(dp, N), free(dn, P)
        if fn == 0 and fp != 0 and fp & (fp - 1) == 0:
            P |= fp
        elif fp == 0 and fn != 0 and fn & (fn - 1) == 0:
            N |= fn
    return P, N


def prop(U, extra=None):
    U = unit(ROWS + ([extra] if extra else []), U)
    P, N = U
    N |= (P >> 4) | (P >> 8) | (P >> 12) | (P >> 16) | (((P << 4) | (P << 8) | (P << 12) | (P << 16)) & M20)
    return P, N


def close(U, fuel, extra=None):
    for _ in range(fuel):
        U = prop(U, extra)
    return U


def clause_ok(U, c):
    P, N = U
    fp, fn = free(c[0], N), free(c[1], P)
    return (fp | fn) != 0 and ((fp & P) != 0 or (fn & N) != 0 or (fp & (fp-1)) != 0
                               or (fn & (fn-1)) != 0 or (fp != 0 and fn != 0))


def rob0(S, U, clauses):
    return (S[0] & U[0] == S[0] and S[1] & U[1] == S[1] and U[0] & U[1] == 0
            and all(clause_ok(U, c) for c in clauses))


def run(fuel_hint, fuel_leaf, fuel_fb):
    stats = {'leaves': 0, 'base_fail': 0, 'fallback': {n: 0 for n in EXTRA}, 'fallback_fail': {n: 0 for n in EXTRA}}

    def leaf(S, U):
        stats['leaves'] += 1
        if not rob0(S, U, ROWS + COLL):
            stats['base_fail'] += 1
        for n, c in EXTRA.items():
            if not clause_ok(U, c):
                stats['fallback'][n] += 1
                U2 = close(S, fuel_fb, c)
                if not rob0(S, U2, ROWS + COLL + [c]):
                    stats['fallback_fail'][n] += 1

    def go(vs, k, S, H):
        if not vs or k == 0:
            leaf(S, close(H, fuel_leaf)); return
        v, rest = vs[0], vs[1:]
        go(rest, k, S, H)
        go(rest, k - 1, (S[0], S[1] | (1 << v)), close((H[0], H[1] | (1 << v)), fuel_hint))

    go(list(range(20)), 5, (0, 0), (0, 0))
    return stats


if __name__ == '__main__':
    for fh, fl, ff in [(1, 0, 4), (2, 0, 4), (2, 1, 4), (3, 0, 6)]:
        print(f'fuel hint={fh} leaf={fl} fallback={ff}:', run(fh, fl, ff), flush=True)
