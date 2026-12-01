#!/usr/bin/env python3
"""Independent implementations: no imports from explore.py.

Audits Hall versus capacitated max flow, randomly selected label ties with
per-move checks, and the preselected-witness sprinkling implication exactly.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, factorial, ceil, exp, log
from pathlib import Path
import json
import random


def induced_counts(n, edges):
    answer = []
    for mask in range(1, 2**n):
        S = {v for v in range(n) if mask & (2**v)}
        answer.append((S, sum(u in S and v in S for u, v in edges)))
    return answer


def flow_possible(n, b, edges):
    """Edmonds--Karp on keys -> buckets, not cloned slots."""
    m = len(edges)
    source, sink = n+m, n+m+1
    count = n+m+2
    cap = [[0]*count for _ in range(count)]
    for i, pair in enumerate(edges):
        cap[source][i] = 1
        for v in set(pair):
            cap[i][m+v] = 1
    for v in range(n):
        cap[m+v][sink] = b
    value = 0
    while True:
        parent = {source: None}
        Q = deque([source])
        while Q and sink not in parent:
            u = Q.popleft()
            for v in range(count):
                if cap[u][v] and v not in parent:
                    parent[v] = u
                    Q.append(v)
        if sink not in parent:
            return value == m
        v = sink
        while parent[v] is not None:
            u = parent[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
        value += 1


def audit_flow():
    checked = 0
    for n, b, max_m in [(1, 1, 3), (2, 2, 6), (3, 1, 5), (3, 2, 7), (4, 2, 6)]:
        kinds = [(v, w) for v in range(n) for w in range(v, n)]
        for m in range(max_m+1):
            for edges in combinations_with_replacement(kinds, m):
                hall = all(e <= b*len(S) for S, e in induced_counts(n, edges))
                assert hall == flow_possible(n, b, edges)
                checked += 1
    return checked


def audit_random_ties():
    rng = random.Random(189270)
    moves = instances = 0
    for _ in range(3000):
        n, b = rng.randrange(1, 8), rng.randrange(2, 6)
        m = rng.randrange(0, b*n+1)
        E = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
        rho = max([F(e, len(S)) for S, e in induced_counts(n, E)] + [F(0)])
        if rho >= b:
            continue
        L = {v: 0 for v in range(b*n)}
        store = {}
        M = 0
        bound = F(b, 1)/(b-rho)
        for j in range(1, m+1):
            pending = j-1
            while pending is not None:
                allowed = {b*v+i for v in E[pending] for i in range(b)}
                low = min(L[v] for v in allowed)
                v = rng.choice(sorted(w for w in allowed if L[w] == low))
                new = 1 + min(L[w] for w in allowed-{v})
                assert new > L[v]
                L[v] = new
                evictee = store.get(v)
                store[v] = pending
                pending = evictee
                M += 1
                # All checks are recomputed from scratch, including the
                # essential fact that WHOLE buckets lie in the previous tail.
                assert M <= sum(L.values()) <= bound*j
                for slot, x in store.items():
                    C = {b*u+i for u in E[x] for i in range(b)}
                    assert slot in C
                    assert all(L[slot] <= 1+L[w] for w in C)
                assert all(L[v] == 0 for v in set(L)-set(store))
                for level in range(1, max(L.values())+1):
                    hi = {v for v in L if L[v] >= level+1}
                    lo = {v for v in L if L[v] >= level}
                    full = {u for u in range(n) if all(b*u+i in lo for i in range(b))}
                    assert all(set(E[store[v]]) <= full for v in hi)
                    e_full = sum(u in full and w in full for u, w in E)
                    assert len(hi) <= e_full <= rho*len(full)
                    assert len(hi) <= rho*F(len(lo), b)
        instances += 1
        moves += M
    return dict(seed=189270, instances=instances, moves= moves)


def probability_multiset(edges, n):
    counts = {}
    for edge in edges:
        counts[edge] = counts.get(edge, 0)+1
    denominator = 1
    for c in counts.values():
        denominator *= factorial(c)
    ways = factorial(len(edges))//denominator
    return F(ways * 2**sum(u != v for u, v in edges), n**(2*len(edges)))


def audit_constants_and_parameterization():
    assert exp(1) < 3
    assert log(2) < 0.75
    assert (1-log(2))/2 > 1/8
    cases = 0
    for b in range(2, 501):
        a = F(1, 10000)
        A_fourth = 81*4**(3*b)
        # The exact identity underlying the universal quarter bound.
        assert A_fourth*a**(3*b-4) == F(24, 100)**4*(4*a)**(3*b-6)
        assert A_fourth*a**(3*b-4) < F(1, 256)
        for eps in [F(1, 10**12), F(1, 10**6), F(1, 10), F(999, 1000)]:
            eta = b*eps*a/16
            K = ceil(F(b)/eta)
            assert K == ceil(F(160000)/eps)
            assert eta < F(b, 4)
            assert 4*b*K <= 640000*b/eps+4*b
            cases += 1
    # Symbolic parameter translation tested with exact rational inputs.
    for b in range(1, 51):
        for unused_threshold in [F(1, 2), F(1, 10), F(1, 10**6)]:
            delta = F(99, 100)**b
            cb = 1-unused_threshold
            gap = delta*unused_threshold
            load = 1-(1+delta)*unused_threshold
            assert load == cb-gap
            assert 1/(delta*unused_threshold) == 1/gap
    dw_cases = 0
    for overhead in [F(1, 10), F(1, 1000), F(1, 10**6)]:
        unused = overhead/(1+overhead)
        assert 1-unused == 1/(1+overhead)
        least_b = ceil(float(F(79, 5))*log(1/float(overhead)))
        assert least_b >= 15.8*log(1/float(overhead))
        assert least_b-1 < 15.8*log(1/float(overhead))
        dw_cases += 1
    return dict(boundary_parameter_checks=cases, delta_translation_checks=150,
                dietzfelbinger_weidling_parameter_checks=dw_cases)


def audit_sprinkling():
    n, b, m, r = 3, 2, 4, 3
    types = [(u, v) for u in range(n) for v in range(u, n)]
    extras = list(combinations_with_replacement(types, r))
    weights = [probability_multiset(E, n) for E in extras]
    assert sum(weights) == 1
    checked = 0
    for old in combinations_with_replacement(types, m):
        # Select a single witness before exposing any of the added edges.
        possible = [(S, e) for S, e in induced_counts(n, old) if F(e, len(S)) > F(3, 2)]
        if not possible:
            continue
        S, e = possible[0]
        successful = F(0)
        dominated = F(0)
        for extra, weight in zip(extras, weights):
            X = sum(u in S and v in S for u, v in extra)
            ok = all(count <= b*len(T) for T, count in induced_counts(n, old+extra))
            if ok:
                successful += weight
                assert e+X <= b*len(S)
            if X <= b*len(S)-e:
                dominated += weight
        p = F(len(S)**2, n**2)
        exact_tail = sum((F(comb(r, k))*p**k*(1-p)**(r-k)
                          for k in range(r+1) if k <= b*len(S)-e), F(0))
        assert dominated == exact_tail
        assert successful <= exact_tail
        checked += 1
    return dict(base_graphs_with_selected_witness=checked, added_edge_multisets=len(extras))


def main():
    result = {'independent': True, 'imports_explore': False}
    for name, fn in [('maxflow_vs_hall', audit_flow), ('random_ties', audit_random_ties),
                     ('sprinkling', audit_sprinkling),
                     ('constants_and_parameterization', audit_constants_and_parameterization)]:
        result[name] = fn()
        Path('audit_checks.json').write_text(json.dumps(result, indent=2)+'\n')
        print(name, 'PASS', flush=True)


if __name__ == '__main__':
    main()
