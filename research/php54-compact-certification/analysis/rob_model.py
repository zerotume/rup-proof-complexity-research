"""Independent bitmask model of RobS for PHP(5,4) (+ one extra clause).

Literal ((p,h),b) has variable v = 4p+h and bit index 2v + (0 if b else 1),
matching the mask-valued names (a..., u...) in the released certificates.

Model facts used (both are proved on paper in REPORT.md and must be
formalised before any kernel checker relies on them):
  (F1) RobS G 0 S  <->  the UP closure of S is consistent and calm.
  (F2) RobS G k S  <->  RobS G k (cl S)   (robustness depends only on closure).
This script is a measurement tool only; it certifies nothing.
"""
import sys, time
from functools import lru_cache

M, N = 5, 4
NV = M * N
EVEN = sum(1 << (2 * v) for v in range(NV))   # positive literals
ODD = EVEN << 1                                  # negative literals


def lit(p, h, b):
    return 1 << (2 * (N * p + h) + (0 if b else 1))


def neg(U):
    return ((U & EVEN) << 1) | ((U & ODD) >> 1)


def php_clauses():
    cs = []
    for p in range(M):
        cs.append(sum(lit(p, h, True) for h in range(N)))
    for h in range(N):
        for p in range(M):
            for q in range(p + 1, M):
                cs.append(lit(p, h, False) | lit(q, h, False))
    return cs


PHP = php_clauses()


def clause_mask(lits):
    return sum(lit(p, h, b) for ((p, h), b) in lits)


class Model:
    def __init__(self, extra=None):
        self.clauses = PHP + ([extra] if extra is not None else [])
        self.closures = 0
        self.memo = {}
        self.calls = 0

    def closure(self, S):
        """Return closure mask, or None on conflict/inconsistency."""
        self.closures += 1
        U = S
        if U & neg(U):
            return None
        changed = True
        while changed:
            changed = False
            nU = neg(U)
            for D in self.clauses:
                free = D & ~nU
                if free == 0:
                    return None             # clause falsified -> not calm
                if free & (free - 1) == 0 and not (free & U):
                    U |= free
                    if U & neg(U):
                        return None
                    changed = True
                    nU = neg(U)
        return U

    def rob(self, k, S, memo=True):
        self.calls += 1
        U = self.closure(S)
        if U is None:
            return False
        if k == 0:
            return True
        key = (k, U)
        if memo and key in self.memo:
            return self.memo[key]
        assigned = U | neg(U)
        ok = True
        for v in range(NV):
            pos, ng = 1 << (2 * v), 1 << (2 * v + 1)
            if assigned & pos:
                continue
            if not (self.rob(k - 1, U | ng, memo) or self.rob(k - 1, U | pos, memo)):
                ok = False
                break
        if memo:
            self.memo[key] = ok
        return ok


REMAINING = {
    'D2': [((3,3),True),((4,1),False),((4,2),False)],
    'D3': [((3,3),False),((4,1),False),((4,2),False)],
    'D4': [((3,3),False),((4,0),True),((4,1),True),((4,2),True)],
    'D5': [((3,1),True),((3,2),True),((3,3),True),((4,1),True),((4,2),True),((4,3),True)],
    'D6': [((2,3),True),((3,2),True),((3,3),True),((4,1),True),((4,2),True),((4,3),True)],
    'D7': [((2,3),True),((3,2),True),((3,3),True),((4,1),False)],
    'D8': [((2,3),True),((3,2),False),((4,1),False)],
    'D9': [((2,3),False),((3,2),False),((4,1),False)],
    'L1': [((4,1),False),((4,2),False),((4,3),False)],
}

if __name__ == '__main__':
    names = sys.argv[1:] or ['base'] + list(REMAINING)
    for name in names:
        extra = None if name == 'base' else clause_mask(REMAINING[name])
        m = Model(extra)
        t = time.time()
        r = m.rob(5, 0)
        states = {}
        for (k, _), val in m.memo.items():
            states.setdefault(k, [0, 0])[0 if val else 1] += 1
        print(f'{name}: rob5={r} closures={m.closures} memo_states={len(m.memo)} '
              f'by_level(true,false)={dict(sorted(states.items()))} {time.time()-t:.1f}s', flush=True)
