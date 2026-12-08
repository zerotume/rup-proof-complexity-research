"""Lemma R3 premise: for every set T of <=5 negative literals:
 direct falsification, or conflict-free closure, or (|T| = 5 and for every t in T
 the flipped set (T - t) + (positive t) has a conflict-free closure)."""
import itertools, collections
from simulate_fast import ROWS, COLL, EXTRA, close, rob0
def direct(S, G):   # clause falsified by mask pair S=(P,N)
    return any((dp & ~S[1]) == 0 and (dn & ~S[0]) == 0 for dp, dn in G)
def main():
  for name, extra in [('base', None)] + list(EXTRA.items()):
    G = ROWS + COLL + ([extra] if extra else [])
    sizes = collections.Counter(); fail = 0; flips = 0
    for k in range(6):
        for vs in itertools.combinations(range(20), k):
            T = (0, sum(1 << v for v in vs))
            if direct(T, G) or rob0(T, close(T, 8, extra), G): continue
            sizes[k] += 1
            ok = k == 5
            for v in vs:
                F = (1 << v, T[1] ^ (1 << v)); flips += 1
                if not (direct(F, G) or rob0(F, close(F, 8, extra), G)): ok = False
            if not ok: fail += 1
    print(name, 'bad sets by size', dict(sizes), 'flip checks', flips, 'UNRESOLVED', fail, flush=True)

if __name__ == '__main__':
    main()
