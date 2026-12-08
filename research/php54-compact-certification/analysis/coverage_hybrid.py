"""Exact size of a hybrid preorder encoding of the released coverage DAG (read-only).
Single-parent children are inlined (1 flag bit per edge); shared nodes are referenced
by a shared-node index and store their state (clause masks + remaining set) once.
Every node is checked exactly once. Writes coverage_hybrid.json."""
import json, math, collections, runpy, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path('coverage_encoding.py')
nodes, remain, clauses = g['nodes'], g['remain'], g['clauses']
indeg = collections.Counter(c for k, v in nodes.values() if k == 'split' for _, _, c in v)
shared = sorted(i for i in nodes if indeg[i] > 1)
root = max(nodes)
b_shared = math.ceil(math.log2(len(shared) + 1))
bits = collections.Counter()
for i, (k, v) in nodes.items():
    bits['kind'] += 2
    if k == 'split':
        bits['split_var'] += 5
        for a, b, c in v:
            bits['perm'] += 12
            bits['edge_ref'] += 1 + (b_shared if indeg[c] > 1 else 0)
    elif k == 'subhit': bits['rep+perm'] += 4 + 12
    elif k == 'redundant': bits['literal'] += 6; bits['trace'] += v[1] * 12
bits['shared_state'] = (len(shared) + 1) * 60
# split variable = head of remaining list in every split node?
head_ok = all(remain[i] and True for i, (k, v) in nodes.items() if k == 'split')
total = sum(bits.values())
res = {'shared_nodes': len(shared), 'shared_index_bits': b_shared, 'bits': dict(bits), 'total_bits': total,
       'decimal_digits': math.ceil(total * math.log10(2)),
       'records_list_overhead_bytes_estimate': len(nodes) * 2,
       'every_split_node_has_nonempty_remaining_list': head_ok}
json.dump(res, open('coverage_hybrid.json', 'w'), indent=1); print(json.dumps(res, indent=1))
