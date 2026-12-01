#!/usr/bin/env python3
"""Reproducible finite checks for primary; standard library only.

Exhaustion uses unordered candidate pairs, with exact multiplicity weights
when computing probabilities under independent ordered uniform hashes.
No simulation is used as a proof of an asymptotic claim.
"""
from collections import deque
from fractions import Fraction
from itertools import product
from math import ceil, comb, exp, floor, log, sqrt
from pathlib import Path
import argparse
import json
import random


def density(n, edges):
    """Maximum induced edge/vertex ratio, counting each loop once."""
    best = Fraction(0)
    witness = 0
    for mask in range(1, 1 << n):
        count = sum(bool(mask >> u & 1) and bool(mask >> v & 1)
                    for u, v in edges)
        value = Fraction(count, bin(mask).count('1'))
        if value > best:
            best, witness = value, mask
    return best, witness


def brute_placement(n, b, edges):
    """Independent exhaustive bucket assignment, with capacity pruning."""
    loads = [0] * n

    def visit(i):
        if i == len(edges):
            return True
        for v in sorted(set(edges[i])):
            if loads[v] < b:
                loads[v] += 1
                if visit(i + 1):
                    loads[v] -= 1
                    return True
                loads[v] -= 1
        return False

    return visit(0)


class LabelTable:
    def __init__(self, n, b, edges, reverse=False, rho=None, check=True):
        assert b >= 2
        self.n, self.b, self.edges = n, b, edges
        self.labels = [0] * (n * b)
        self.resident = [None] * (n * b)
        self.choices = [tuple(sorted({v * b + j for v in pair
                                     for j in range(b)})) for pair in edges]
        self.reverse, self.rho, self.check = reverse, rho, check
        self.moves = 0
        self.max_label = 0
        self.max_insertion = 0

    def audit(self, j):
        L, R = self.labels, self.resident
        assert self.moves <= sum(L)
        ids = [x for x in R if x is not None]
        assert len(ids) == len(set(ids)) <= j
        for v, x in enumerate(R):
            if x is None:
                assert L[v] == 0
            else:
                assert L[v] >= 1 and v in self.choices[x]
                assert all(L[v] <= L[u] + 1 for u in self.choices[x])
        if self.rho is not None and self.rho < self.b:
            q = self.rho / self.b
            counts = [sum(x >= k for x in L) for k in range(1, max(L) + 2)]
            for k in range(len(counts) - 1):
                assert counts[k + 1] <= q * counts[k]
            assert sum(L) <= Fraction(self.b * j, 1) / (self.b - self.rho)

    def insert(self, key, move_limit=10000):
        start = self.moves
        x = key
        while True:
            if self.moves - start >= move_limit:
                return False
            C = self.choices[x]
            v = min(C, key=lambda u: (self.labels[u], -u if self.reverse else u))
            old = self.labels[v]
            self.labels[v] = 1 + min(self.labels[u] for u in C if u != v)
            assert self.labels[v] > old
            self.resident[v], x = x, self.resident[v]
            self.moves += 1
            if self.check:
                self.audit(key + 1)
            if x is None:
                self.max_insertion = max(self.max_insertion, self.moves - start)
                self.max_label = max(self.max_label, max(self.labels))
                return True


def exact_cases():
    reports = []
    # Every ordered sequence over unordered edge TYPES, including loops.
    # Endpoints order has no effect on either feasibility or the algorithm.
    for n, b, max_m in [(1, 2, 3), (2, 1, 3), (2, 2, 5), (3, 1, 4),
                         (3, 2, 6), (3, 3, 5)]:
        types = [(u, v) for u in range(n) for v in range(u, n)]
        feasible = strict = total = runs = 0
        max_moves = 0
        by_m = []
        for m in range(max_m + 1):
            legal_weight = 0
            for edges in product(types, repeat=m):
                total += 1
                rho, _ = density(n, edges)
                hall = rho <= b
                assert brute_placement(n, b, edges) == hall
                weight = 2 ** sum(u != v for u, v in edges)
                if hall:
                    feasible += 1
                    legal_weight += weight
                if b >= 2 and rho < b:
                    strict += 1
                    for reverse in [False, True]:
                        t = LabelTable(n, b, edges, reverse=reverse, rho=rho)
                        K = ceil(Fraction(b)/(b-rho))
                        assert all(t.insert(i, move_limit=K*(i+1)-t.moves) for i in range(m))
                        assert t.moves <= Fraction(b * m, 1) / (b - rho)
                        runs += 1
                        max_moves = max(max_moves, t.moves)
            probability = Fraction(legal_weight, n ** (2 * m))
            by_m.append({'m': m, 'feasible_probability': str(probability)})
        reports.append(dict(n=n, b=b, max_m=max_m, sequences=total,
                            feasible=feasible, strict_density_sequences=strict,
                            label_runs=runs, max_total_moves=max_moves,
                            exact_probabilities=by_m))
    return reports


def cutoff_checks():
    runs = []
    for K in range(1, 6):
        # A third two-choice loop cannot fit in a capacity-two singleton.
        # Artificial small K exercises exactly the same global stopping rule.
        table = LabelTable(1, 2, [(0, 0)]*3)
        completed = 0
        for i in range(3):
            if not table.insert(i, move_limit=K*(i+1)-table.moves):
                assert i == 2
                assert table.moves == K*(i+1)
                break
            completed += 1
        assert completed == 2
        runs.append({'K': K, 'completed': completed, 'moves_at_abort': table.moves})
    return runs


def finite_probability_bounds():
    """Check the proof's binomial/union bounds against exact probabilities."""
    count = 0
    worst_ratio = 0.0
    for n in range(1, 41):
        for b in range(2, 9):
            m = b * n
            d = Fraction(3*b, 4)
            A_fourth = 81 * 4 ** (3*b)
            for s in range(1, n + 1):
                if Fraction(4 * s, n) >= 1:
                    continue
                k = ceil(d * s)
                if k > m:
                    continue
                p = Fraction(s * s, n * n)
                actual = sum(Fraction(comb(m, j)) * p ** j * (1-p) ** (m-j)
                             for j in range(k, m + 1))
                subset_union = Fraction(comb(n, s)) * actual
                # Fourth powers make all quarter-integral exponents exact.
                rhs_fourth = Fraction(A_fourth ** s) * Fraction(s, n) ** ((3*b-4)*s)
                assert subset_union ** 4 <= rhs_fourth
                crude_union = Fraction(comb(n, s) * comb(m, k)) * p ** k
                assert subset_union <= crude_union
                assert crude_union ** 4 <= rhs_fourth
                count += 1
                log_ratio = (log(subset_union.numerator)-log(subset_union.denominator)
                             -(log(rhs_fourth.numerator)-log(rhs_fourth.denominator))/4)
                worst_ratio = max(worst_ratio, exp(log_ratio))
    constants = []
    alpha = Fraction(1, 10000)
    for b in range(2, 501):
        A_fourth = 81*4**(3*b)
        # A*alpha^(3b/4-1) <= 1/4, checked exactly by fourth powers.
        assert A_fourth*alpha ** (3*b-4) <= Fraction(1, 256)
        assert Fraction(4) * alpha < 1
        for eps in [Fraction(1, 10**8), Fraction(1, 1000), Fraction(1, 10), Fraction(9, 10)]:
            eta = b*eps*alpha/16
            K = ceil(Fraction(b, 1)/eta)
            assert K == ceil(Fraction(160000, 1)/eps)
            assert eta < Fraction(b, 4)
            n = ceil(Fraction(4, 1)/(b*eps))
            # Minimum over phase of the two floors is >= floor(b*eps*n/2).
            r_min = floor(b*eps*n/2)
            assert r_min >= b*eps*n/4
            mu_min = b*eps*alpha/4
            assert mu_min >= 4*eta
        if b <= 8:
            constants.append({'b': b, 'A_b_fourth_power': A_fourth,
                              'A_times_alpha_power': float(A_fourth*alpha**(3*b-4))**0.25})
    # Independent exact binomial lower tails for the Chernoff step.
    chernoff = 0
    for r in range(1, 100):
        for p in [Fraction(1, 100), Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(9, 10)]:
            mu = r*p
            tail = sum(Fraction(comb(r, j))*p**j*(1-p)**(r-j)
                       for j in range(floor(mu/4)+1))
            assert float(tail) <= exp(-float(mu)/8) + 1e-14
            chernoff += 1
    tail_sum_checks = 0
    for b in range(2, 9):
        d = 3*b/4
        A = 3*4**d
        for n in [10**6, 10**7, 10**8]:
            x = A*n**(-(d-1)/2)
            assert x < 1
            B = sum(exp(s*(log(A)+(d-1)*log(s/n)))
                    for s in range(1, n//10000+1))
            displayed = x/(1-x) + exp(-floor(sqrt(n))*log(4))/3
            assert B <= displayed
            tail_sum_checks += 1
    return dict(exact_small_set_inequalities=count,
                max_actual_over_displayed_bound=worst_ratio,
                constants_verified_b_range=[2, 500], constants=constants,
                exact_chernoff_checks=chernoff,
                geometric_tail_sum_checks=tail_sum_checks)


def susceptibility_checks():
    results = []
    for n in range(2, 7):
        m = (n-1)//2
        types = [(u, v) for u in range(n) for v in range(u, n)]
        total_size = 0
        for edges in product(types, repeat=m):
            adjacency = [set() for _ in range(n)]
            for u, v in edges:
                adjacency[u].add(v)
                adjacency[v].add(u)
            seen, stack = {0}, [0]
            while stack:
                for v in adjacency[stack.pop()] - seen:
                    seen.add(v)
                    stack.append(v)
            weight = 2 ** sum(u != v for u, v in edges)
            total_size += weight * len(seen)
        actual = Fraction(total_size, n ** (2*m))
        upper = Fraction(1, 1) / (1-Fraction(2*m, n))
        assert actual <= upper
        results.append(dict(n=n, m=m, expected_component=str(actual), bound=str(upper)))
    return results


def b1_bfs_checks():
    checked = 0
    for n, max_m in [(1, 2), (2, 3), (3, 4)]:
        kinds = [(u, v) for u in range(n) for v in range(u, n)]
        for m in range(max_m+1):
            for E in product(kinds, repeat=m):
                resident = [None]*n
                success = True
                for key, pair in enumerate(E):
                    parent = {v: None for v in set(pair)}
                    Q = deque(parent)
                    free = None
                    scanned = 0
                    while Q:
                        v = Q.popleft()
                        scanned += 1
                        if resident[v] is None:
                            free = v
                            break
                        old = resident[v]
                        for w in set(E[old]):
                            if w not in parent:
                                parent[w] = v
                                Q.append(w)
                    assert scanned <= n
                    if free is None:
                        success = False
                        assert not brute_placement(n, 1, E[:key+1])
                        break
                    v = free
                    while parent[v] is not None:
                        u = parent[v]
                        resident[v] = resident[u]
                        v = u
                    resident[v] = key
                    assert sorted(x for x in resident if x is not None) == list(range(key+1))
                    assert all(v in E[x] for v, x in enumerate(resident) if x is not None)
                assert success == brute_placement(n, 1, E)
                checked += 1
    return {'sequences': checked, 'includes_loops_and_full_tables': True}


def adversarial_chain_checks():
    """Independent 0/1 shortest augmenting path: intra-bucket move costs zero."""
    reports = []
    for b in range(1, 6):
        for t in [1, 2, 5, 20]:
            # b-1 immobile loops at every chain vertex, and t movable edges.
            edges = [(v, v) for v in range(t+1) for _ in range(b-1)]
            assigned = [v for v in range(t+1) for _ in range(b-1)]
            edges += [(v, v+1) for v in range(t)]
            assigned += list(range(t))
            resident = [[] for _ in range(t+1)]
            for x, v in enumerate(assigned):
                resident[v].append(x)
            dist = {0: 0}
            queue = deque([0])
            answer = None
            while queue:
                u = queue.popleft()
                if len(resident[u]) < b:
                    answer = dist[u]
                    break
                for x in resident[u]:
                    for v in set(edges[x]):
                        if v not in dist:
                            dist[v] = dist[u] + 1
                            queue.append(v)
            assert answer == t
            n = 10*(t+1)
            final_keys = len(edges)+1
            assert final_keys == b*(t+1)
            assert Fraction(final_keys, b*n) == Fraction(1, 10)
            reports.append(dict(b=b, t=t, minimum_relocations=answer, padded_load='1/10'))
    return reports


def random_checks():
    rng = random.Random(27020261201)
    reports = []
    for b, load in [(1, 0.45), (2, 0.85), (3, 0.93), (4, 0.95)]:
        if b == 1:
            continue  # b=1 has its own exact susceptibility checks above.
        for n in [200, 1000, 5000]:
            m = floor(load*b*n)
            edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
            table = LabelTable(n, b, edges, check=False)
            ok = all(table.insert(i, move_limit=1000000) for i in range(m))
            assert ok
            reports.append(dict(n=n, b=b, load=load, keys=m, moves=table.moves,
                                moves_per_key=table.moves/m,
                                max_single_insertion=table.max_insertion,
                                max_label=table.max_label))
    return dict(seed=27020261201, runs=reports)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', default='checks.json')
    args = parser.parse_args()
    report = {}
    for name, fn in [('exact', exact_cases), ('probability_bounds', finite_probability_bounds),
                     ('cutoff', cutoff_checks),
                     ('b1_susceptibility', susceptibility_checks),
                     ('b1_bfs', b1_bfs_checks),
                     ('adversarial_chains', adversarial_chain_checks), ('random', random_checks)]:
        report[name] = fn()
        Path(args.output).write_text(json.dumps(report, indent=2) + '\n')
        print(name, 'PASS', flush=True)
    print('All checks passed; output:', args.output)


if __name__ == '__main__':
    main()
