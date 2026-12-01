#!/usr/bin/env python3
"""Independent hostile audit of primary. Standard library; imports no primary code.

Run: python3 hostile_audit_op270.py > hostile_audit_op270.txt
The random suite reaches 10,000 BUCKETS, not just 10,000 slots. Tests are
diagnostics, not a substitute for the asymptotic proof. Rational min cuts
certify *all* induced-set inequalities on the large random instances.
"""
import argparse
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json
import math
from pathlib import Path
import random
import sys
import time

sys.setrecursionlimit(100000)
SEED = 27018920261201


def emit(kind, **data):
    print(json.dumps(dict(kind=kind, **data), sort_keys=True), flush=True)


def induced_density(n, edges):
    """Exact enumeration, deliberately separate from the flow formulation."""
    best, witness = F(0), 0
    for mask in range(1, 1 << n):
        count = sum((mask >> u & 1) and (mask >> v & 1) for u, v in edges)
        value = F(count, bin(mask).count('1'))
        if value > best:
            best, witness = value, mask
    return best, witness


class Dinic:
    def __init__(self, size):
        self.g = [[] for _ in range(size)]

    def add(self, u, v, cap):
        assert u != v and cap >= 0
        a, b = [v, cap, len(self.g[v])], [u, 0, len(self.g[u])]
        self.g[u].append(a)
        self.g[v].append(b)

    def flow(self, source, sink):
        total = 0
        infinity = 1 + sum(e[1] for e in self.g[source])
        while True:
            level = [-1] * len(self.g)
            level[source] = 0
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v, cap, rev in self.g[u]:
                    if cap and level[v] < 0:
                        level[v] = level[u] + 1
                        queue.append(v)
            if level[sink] < 0:
                return total
            at = [0] * len(self.g)

            def push(u, limit):
                if u == sink:
                    return limit
                while at[u] < len(self.g[u]):
                    edge = self.g[u][at[u]]
                    v, cap, rev = edge
                    if cap and level[v] == level[u] + 1:
                        sent = push(v, min(limit, cap))
                        if sent:
                            edge[1] -= sent
                            self.g[v][rev][1] += sent
                            return sent
                    at[u] += 1
                return 0

            while True:
                sent = push(source, infinity)
                if not sent:
                    break
                total += sent

    def reachable(self, source):
        seen, queue = {source}, deque([source])
        while queue:
            for v, cap, rev in self.g[queue.popleft()]:
                if cap and v not in seen:
                    seen.add(v)
                    queue.append(v)
        return seen


def density_certificate(n, edges, bound):
    """Goldberg cut: cost(S)=2*m*D+2*(bound*|S|-e(S))*D.

    Loops contribute twice to source degree, and no crossing capacity.
    Integral arithmetic checks arbitrary rational bounds without tolerances.
    Returns a violating set if the all-subsets inequality is false.
    """
    bound = F(bound)
    scale, numerator = bound.denominator, bound.numerator
    network = Dinic(n + 2)
    source, sink = n, n + 1
    degree = [0] * n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
        if u != v:
            network.add(u, v, scale)
            network.add(v, u, scale)
    for u, d in enumerate(degree):
        network.add(source, u, d * scale)
        network.add(u, sink, 2 * numerator)
    target = 2 * len(edges) * scale
    value = network.flow(source, sink)
    if value == target:
        return True, None
    subset = network.reachable(source) - {source, sink}
    internal = sum(u in subset and v in subset for u, v in edges)
    assert internal > bound * len(subset)
    return False, dict(vertices=len(subset), internal_edges=internal,
                       density=str(F(internal, len(subset))))


class BucketMatcher:
    """Exact integral placement, with bucket BFS and no slot labels."""
    def __init__(self, n, b, edges):
        self.n, self.b, self.edges = n, b, edges
        self.bins = [[] for _ in range(n)]

    def insert(self, key):
        parent = {v: None for v in self.edges[key]}
        queue = deque(parent)
        scans = 0
        while queue:
            v = queue.popleft()
            scans += 1
            if len(self.bins[v]) < self.b:
                while parent[v] is not None:
                    u, old = parent[v]
                    self.bins[u].remove(old)
                    self.bins[v].append(old)
                    v = u
                self.bins[v].append(key)
                return True, scans
            for old in self.bins[v]:
                for w in self.edges[old]:
                    if w not in parent:
                        parent[w] = (v, old)
                        queue.append(w)
        # Independently verify the obstruction, rather than trusting BFS.
        subset = set(parent)
        residents = {x for u in subset for x in self.bins[u]}
        assert len(residents) == self.b * len(subset)
        assert all(set(self.edges[x]) <= subset for x in residents | {key})
        return False, scans


class SlotLabels:
    """Paper rule implemented anew, including the actual cumulative cutoff.

    Optional diagnostic move limit is explicitly distinguished from K*j.
    Large infeasible graphs would otherwise require billions of useless
    moves to exhaust the paper's intentionally enormous K.
    """
    def __init__(self, n, b, edges, tie='low', seed=SEED):
        assert b >= 2
        self.n, self.b, self.edges = n, b, edges
        self.label = [0] * (n * b)
        self.slot = [-1] * (n * b)
        self.allowed = [tuple(b*u+s for u in sorted(set(pair)) for s in range(b))
                        for pair in edges]
        self.moves = self.phi = self.max_single = self.max_prefix_ratio = 0
        self.max_jump = 0
        self.hist = Counter({0: n * b})
        self.tie, self.rng = tie, random.Random(seed)
        self.move_checks = self.state_checks = 0

    def snapshot(self):
        return (self.label[:], self.slot[:], self.moves, self.phi,
                self.hist.copy(), self.max_single, self.max_prefix_ratio,
                self.max_jump, self.move_checks, self.state_checks,
                self.rng.getstate())

    def restore(self, state):
        (self.label, self.slot, self.moves, self.phi, self.hist,
         self.max_single, self.max_prefix_ratio, self.max_jump,
         self.move_checks, self.state_checks, rng_state) = state
        # Clones prevent the trial insertions from mutating the saved snapshot.
        self.label, self.slot, self.hist = self.label[:], self.slot[:], self.hist.copy()
        self.rng.setstate(rng_state)

    def audit(self, j, rho=None):
        self.state_checks += 1
        L, R, b = self.label, self.slot, self.b
        assert self.phi == sum(L) and self.moves <= self.phi
        assert self.hist == Counter(L)
        occupied = [x for x in R if x != -1]
        assert len(occupied) == len(set(occupied)) <= j
        assert all((x == -1) == (L[v] == 0) for v, x in enumerate(R))
        for v, x in enumerate(R):
            if x != -1:
                assert v in self.allowed[x]
                assert all(L[v] <= L[u] + 1 for u in self.allowed[x])
        tails = [sum(x >= h for x in L) for h in range(1, max(L, default=0) + 2)]
        assert tails[0] <= j
        for i in range(1, len(tails)):
            whole = {v for v in range(self.n)
                     if min(L[b*v:b*(v+1)]) >= i}
            high_keys = [R[v] for v, h in enumerate(L) if h >= i + 1]
            assert all(set(self.edges[x]) <= whole for x in high_keys)
            internal = sum(u in whole and v in whole for u, v in self.edges)
            assert len(high_keys) <= internal
            if rho is not None:
                assert internal <= rho * len(whole)
                assert tails[i] * b <= rho * tails[i-1]
        if rho is not None:
            assert self.phi * (b - rho) <= b * j

    def insert(self, key, j, K, rho=None, every_move=False, diagnostic_limit=None):
        pending, start = key, self.moves
        while pending != -1:
            assert self.moves <= K * j
            if self.moves == K * j:
                return 'PAPER_CUTOFF'
            if diagnostic_limit is not None and self.moves - start >= diagnostic_limit:
                return 'DIAGNOSTIC_LIMIT'
            choices = self.allowed[pending]
            low = min(self.label[v] for v in choices)
            tied = [v for v in choices if self.label[v] == low]
            if self.tie == 'high':
                v = tied[-1]
            elif self.tie == 'random':
                v = self.rng.choice(tied)
            elif self.tie == 'hostile':
                # Prefer occupied locations whose resident also has high labels.
                v = max(tied, key=lambda s: (-1 if self.slot[s] == -1 else
                        min(self.label[u] for u in self.allowed[self.slot[s]]), s))
            else:
                v = tied[0]
            before = self.label[v]
            after = 1 + min(self.label[u] for u in choices if u != v)
            assert after > before
            self.label[v] = after
            self.hist[before] -= 1
            if not self.hist[before]:
                del self.hist[before]
            self.hist[after] += 1
            self.phi += after - before
            self.max_jump = max(self.max_jump, after - before)
            self.slot[v], pending = pending, self.slot[v]
            self.moves += 1
            self.move_checks += 1
            assert self.moves <= self.phi
            # This aggregate check is cheap enough after EVERY large-run move.
            if rho is not None:
                assert self.phi * (self.b - rho) <= self.b * j
            if every_move:
                self.audit(j, rho)
        self.max_single = max(self.max_single, self.moves - start)
        self.max_prefix_ratio = max(self.max_prefix_ratio, self.moves / j)
        return 'OK'


def all_tie_branches(n, b, edges, rho):
    """Explore every tied choice from each reachable state, not two tie rules."""
    choices = [tuple(b*u+s for u in sorted(set(pair)) for s in range(b))
               for pair in edges]
    states, checked = {(tuple([0]*(n*b)), tuple([-1]*(n*b)), 0)}, 0
    K = math.ceil(F(b) / (b-rho))
    for key in range(len(edges)):
        todo = [(L, R, M, key) for L, R, M in states]
        seen, finished = set(), set()
        while todo:
            L, R, M, pending = todo.pop()
            state = L, R, M, pending
            if state in seen:
                continue
            seen.add(state)
            assert M < K*(key+1), 'Still pending at justified cumulative cutoff'
            for v in choices[pending]:
                if L[v] != min(L[u] for u in choices[pending]):
                    continue
                newL, newR = list(L), list(R)
                newL[v] = 1 + min(L[u] for u in choices[pending] if u != v)
                newR[v], evicted = pending, R[v]
                checker = SlotLabels(n, b, edges)
                checker.label, checker.slot = newL, newR
                checker.moves, checker.phi = M+1, sum(newL)
                checker.hist = Counter(newL)
                checker.audit(key+1, rho)
                checked += 1
                if evicted == -1:
                    finished.add((tuple(newL), tuple(newR), M+1))
                else:
                    todo.append((tuple(newL), tuple(newR), M+1, evicted))
        states = finished
        assert states
    return checked


def exhaustive_suite():
    instances = label_runs = states = flow_tests = 0
    for n, b, max_m in [(1, 2, 4), (2, 1, 4), (2, 2, 5),
                         (3, 2, 5), (3, 3, 5), (4, 2, 5)]:
        types = [(u, v) for u in range(n) for v in range(u, n)]
        for m in range(max_m+1):
            for edges in combinations_with_replacement(types, m):
                rho, mask = induced_density(n, edges)
                for bound in {F(b), max(F(0), rho-F(1, 7)), rho, rho+F(1, 11)}:
                    certified, witness = density_certificate(n, edges, bound)
                    assert certified == (rho <= bound)
                    flow_tests += 1
                match = BucketMatcher(n, b, edges)
                feasible = all(match.insert(k)[0] for k in range(m))
                assert feasible == (rho <= b)
                if b >= 2 and rho < b:
                    orders = {tuple(range(m)), tuple(reversed(range(m)))}
                    for order in orders:
                        for tie in ['low', 'high', 'random', 'hostile']:
                            table = SlotLabels(n, b, edges, tie)
                            K = math.ceil(F(b)/(b-rho))
                            for j, key in enumerate(order, 1):
                                assert table.insert(key, j, K, rho, True) == 'OK'
                            label_runs += 1
                            states += table.move_checks
                instances += 1
    branches = 0
    for n, max_m in [(1, 1), (2, 3)]:
        types = [(u, v) for u in range(n) for v in range(u, n)]
        for m in range(max_m+1):
            for edges in product(types, repeat=m):
                rho, _ = induced_density(n, edges)
                if rho < 2:
                    branches += all_tie_branches(n, 2, edges, rho)
    emit('exhaustive', instances=instances, rational_flow_tests=flow_tests,
         label_runs=label_runs, full_per_move_audits=states,
         all_tie_branch_transitions=branches)


def probability_suite():
    arithmetic = 0
    for b in range(2, 31):
        a, d = F(1, 10000), F(3*b, 4)
        # Fourth powers avoid any fractional-power rounding.
        base4 = 81 * 4**(3*b) * a**(3*b-4)
        assert base4 == F(24, 100)**4 * (4*a)**(3*(b-2)) < F(1, 256)
        for n in [10000, 10001, 100000, 1000000]:
            for s in range(1, min(n//10000, 8)+1):
                k = math.ceil(d*s)
                union = F(math.comb(n, s)*math.comb(b*n, k)) * F(s, n)**(2*k)
                rhs4 = (81*4**(3*b))**s * F(s, n)**((3*b-4)*s)
                assert union**4 <= rhs4
                arithmetic += 1
    # Exact probability for a preselected witness, all ordered endpoint pairs.
    cases = 0
    n, b, r = 2, 2, 2
    types = list(product(range(n), repeat=2))
    for old in product(types, repeat=3):
        rho, mask = induced_density(n, old)
        if rho <= F(3, 2):
            continue
        S = {v for v in range(n) if mask >> v & 1}
        internal = sum(u in S and v in S for u, v in old)
        hist, placeable = Counter(), 0
        for extra in product(types, repeat=r):
            X = sum(u in S and v in S for u, v in extra)
            hist[X] += 1
            ok = induced_density(n, old+extra)[0] <= b
            if ok:
                placeable += 1
                assert X <= b*len(S)-internal
        p = F(len(S)**2, n*n)
        denom = n**(2*r)
        for k in range(r+1):
            assert F(hist[k], denom) == math.comb(r, k)*p**k*(1-p)**(r-k)
        assert F(placeable, denom) <= sum((math.comb(r, k)*p**k*(1-p)**(r-k)
                   for k in range(r+1) if k <= b*len(S)-internal), F(0))
        cases += 1
    emit('probability', exact_small_set_arithmetic=arithmetic,
         preselected_witness_cases=cases)


def threshold(b):
    """CSW core equation; used only to choose experiments, not prove results."""
    if b == 1:
        return 0.5

    def tail(k, x):
        term, cumulative = math.exp(-x), math.exp(-x)
        for i in range(1, k):
            term *= x/i
            cumulative += term
        return 1-cumulative

    lo, hi = float(b), float(2*b+2)
    def equation(x):
        return x*tail(b, x) - 2*b*tail(b+1, x)
    assert equation(lo) < 0 < equation(hi)
    for _ in range(80):
        mid = (lo+hi)/2
        if equation(mid) < 0:
            lo = mid
        else:
            hi = mid
    x = (lo+hi)/2
    return x/(2*b*tail(b, x))


def ordered_cases(n, b, edges, rng):
    degree = [0]*n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
    natural = list(range(len(edges)))
    yield 'iid', natural
    yield 'reverse', natural[::-1]
    yield 'high_degree_first', sorted(natural, key=lambda k:
        (-(degree[edges[k][0]]+degree[edges[k][1]]), k))
    # Same final graph; spatially clustered arrivals deliberately violate
    # the usual iid arrival interpretation but are covered by the b>=2 event.
    yield 'clustered', sorted(natural, key=lambda k: (min(edges[k]), max(edges[k]), k))


def random_suite(quick=False):
    rng = random.Random(SEED)
    totals = Counter()
    sizes = [100, 1000, 10000] if not quick else [100, 1000]
    for b in [1, 2, 3, 4, 8]:
        cb = threshold(b)
        emit('threshold', b=b, c_b=cb, formula='CSW (b+1)-core mean degree 2b')
        for n in sizes:
            for gap in [0.02, 0.002, 0.0002]:
                for replicate in range(2):
                    m = math.floor((cb-gap)*b*n)
                    edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
                    eps = F(str(gap))
                    eta = F(b)*eps/160000
                    bound = F(b)-eta if b >= 2 else F(b)
                    certified, witness = density_certificate(n, edges, bound)
                    K = math.ceil(F(160000)/eps)
                    for order_name, order in ordered_cases(n, b, edges, rng):
                        matcher = BucketMatcher(n, b, edges)
                        before_bad, bfs_scans = [], 0
                        bad = None
                        for key in order:
                            ok, scans = matcher.insert(key)
                            bfs_scans += scans
                            if not ok:
                                bad = key
                                break
                            before_bad.append(key)
                        if b >= 2 and certified:
                            assert bad is None
                        if b == 1:
                            # At capacity one density=1 is legal, not strict.
                            assert (bad is None) == certified
                            emit('b1_run', n=n, b=b, gap=gap, replicate=replicate,
                                 order=order_name, m=m, completed=len(before_bad),
                                 scans=bfs_scans, feasible=bad is None,
                                 iid_expected_scan_bound=1/gap if order_name=='iid' else None)
                            totals['b1_runs'] += 1
                            continue
                        tie = {'iid':'low', 'reverse':'high',
                               'high_degree_first':'hostile', 'clustered':'random'}[order_name]
                        table = SlotLabels(n, b, edges, tie, SEED+replicate)
                        for j, key in enumerate(before_bad, 1):
                            result = table.insert(key, j, K, bound if certified else None,
                                                  every_move=False)
                            assert result == 'OK'
                            # Full invariant/tail reconstruction at selected prefixes.
                            if j in {1, len(before_bad)//2, len(before_bad)}:
                                table.audit(j, bound if certified else None)
                        outcome = 'OK'
                        if bad is not None:
                            outcome = table.insert(bad, len(before_bad)+1, K,
                                                   diagnostic_limit=1000)
                            assert outcome == 'DIAGNOSTIC_LIMIT'
                            table.audit(len(before_bad)+1)
                        max_label = max(table.label, default=0)
                        emit('label_run', n=n, b=b, gap=gap, replicate=replicate,
                             order=order_name, tie=tie, m=m, completed=len(before_bad),
                             feasible=bad is None, density_certified=certified,
                             density_witness=witness, outcome=outcome, moves=table.moves,
                             potential=table.phi, max_label=max_label,
                             max_single=table.max_single,
                             max_prefix_moves_per_key=table.max_prefix_ratio,
                             full_state_audits=table.state_checks, every_move_checks=table.move_checks,
                             K=K, eta=str(eta))
                        totals['label_runs'] += 1
                        totals['label_moves'] += table.move_checks
                        totals['full_state_audits'] += table.state_checks
                        totals['certified_runs'] += certified
                        totals['infeasible_runs'] += bad is not None
    emit('random_summary', seed=SEED, **totals)


def adversarial_suite():
    # Real K is tested to exhaustion on a tiny impossible graph. This costs
    # about two million moves, deliberately auditing unsuccessful executions.
    eps = F(4, 5)  # 0.8 < c_2
    K = math.ceil(F(160000)/eps)
    t = SlotLabels(1, 2, [(0, 0)]*3, 'high')
    assert t.insert(0, 1, K) == t.insert(1, 2, K) == 'OK'
    assert t.insert(2, 3, K) == 'PAPER_CUTOFF'
    assert t.moves == 3*K
    t.audit(3)
    emit('actual_cutoff', b=2, epsilon=str(eps), K=K, cumulative_moves=t.moves,
         completed=2, pending=1, outcome='PAPER_CUTOFF')
    # A dense island is infeasible although its padded global load is small.
    edges = [(0, 0)]*3
    assert not density_certificate(100, edges, F(2))[0]
    emit('negative_control_global_load', n=100, b=2, m=3,
         global_load=0.015, feasible=False)
    # Naively writing target load as 1-epsilon exceeds c_2.
    rng = random.Random(SEED+17)
    edges = [(rng.randrange(10000), rng.randrange(10000)) for _ in range(19800)]
    ok, witness = density_certificate(10000, edges, F(2))
    assert not ok
    emit('negative_control_wrong_threshold', n=10000, b=2, load=0.99,
         c_b=threshold(2), feasible=ok, witness=witness)
    # Saturated yet feasible subsets do not meet strict density slack.
    edges = [(0, 0)]*2
    assert density_certificate(2, edges, F(2))[0]
    assert not density_certificate(2, edges, F(199, 100))[0]
    emit('negative_control_strict_slack', edges=edges, feasible=True, rho=2)
    # Adaptive attacker: at each insertion try every remaining key from an
    # identical snapshot, then commit whichever insertion is most expensive.
    adaptive_runs = adaptive_moves = 0
    for b in [2, 3, 4]:
        n = 36
        edges = [(rng.randrange(n), rng.randrange(n))
                 for _ in range(math.floor((threshold(b)-0.04)*b*n))]
        # Exact all-subsets check supplies the valid rational potential bound.
        bound = F(b)-F(1, 10*n)
        certified, _ = density_certificate(n, edges, bound)
        if not certified:
            continue
        table = SlotLabels(n, b, edges, 'hostile')
        remaining = set(range(len(edges)))
        K = math.ceil(F(b)/(b-bound))
        for j in range(1, len(edges)+1):
            state = table.snapshot()
            best = None
            for key in sorted(remaining):
                table.restore(state)
                assert table.insert(key, j, K, bound) == 'OK'
                candidate = (table.moves-state[2], key)
                if best is None or candidate > best:
                    best = candidate
            table.restore(state)
            assert table.insert(best[1], j, K, bound, True) == 'OK'
            remaining.remove(best[1])
        adaptive_runs += 1
        adaptive_moves += table.moves
        emit('adaptive_order', n=n, b=b, m=len(edges), rho_bound=str(bound),
             moves=table.moves, potential=table.phi, max_single=table.max_single)
    emit('adversarial_summary', adaptive_runs=adaptive_runs, committed_moves=adaptive_moves)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true', help='omit n=10,000 random suite')
    args = parser.parse_args()
    start = time.monotonic()
    emit('start', seed=SEED, python=sys.version.split()[0],
         imports_primary=False, quick=args.quick,
         limits='Finite diagnostics do not prove asymptotics or novelty.')
    exhaustive_suite()
    probability_suite()
    adversarial_suite()
    random_suite(args.quick)
    emit('COMPLETE', status='PASS', seconds=round(time.monotonic()-start, 3))


if __name__ == '__main__':
    main()
