"""Lemma R-cores premise check (exact semantics intended for the Lean lemma).

For formula G (PHP(5,4) + optional clause) and a core list:
 (H1) every set T of <=5 negative literals: direct falsification, or contains a core,
      or conflict-free UP closure;
 (H2) for each core B and n in B, root R = (B - n) + (opposite of n); every T of
      <= 5-|B| negative literals on variables not positive in R: direct, or
      conflict-free closure of R + T.
Cores are found deterministically: bad sets in lexicographic order; try the whole
set (size 5) first, then 4-subsets in lexicographic order.
"""
import itertools, json
from simulate_fast import ROWS, COLL, EXTRA, close, rob0
from check_lemma_r3 import direct
NAME = lambda v: f"x{v//4}{v%4}"

def ok(S, G, extra):
    return direct(S, G) or rob0(S, close(S, 10, extra), G)

def escape_ok(B, G, extra):
    size = len(B)
    for n in B:
        R = (1 << n, sum(1 << v for v in B if v != n))
        free = [v for v in range(20) if v != n]
        for k in range(5 - size + 1):
            for vs in itertools.combinations(free, k):
                S = (R[0], R[1] | sum(1 << v for v in vs))
                if not ok(S, G, extra): return False
    return True

def analyse(extra):
    G = ROWS + COLL + ([extra] if extra else [])
    cores = []; checks = 0
    for k in range(6):
        for vs in itertools.combinations(range(20), k):
            T = (0, sum(1 << v for v in vs)); checks += 1
            if ok(T, G, extra) or any(set(c) <= set(vs) for c in cores): continue
            for size in range(k, 1, -1):
                found = None
                for sub in itertools.combinations(vs, size):
                    if escape_ok(sub, G, extra): found = sub; break
                if found: cores.append(found); break
            else:
                return None, checks
    return cores, checks

out = {}
for name, extra in [('base', None)] + list(EXTRA.items()):
    cores, checks = analyse(extra)
    out[name] = None if cores is None else [[NAME(v) for v in c] for c in cores]
    sizes = None if cores is None else sorted(len(c) for c in cores)
    print(name, 'FAILED' if cores is None else f'{len(cores)} cores, sizes {sizes}', flush=True)
json.dump(out, open('cores.json', 'w'), indent=1)
