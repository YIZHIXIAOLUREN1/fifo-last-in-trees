"""Exhaustive small oracles for the reduction, fill bound and residual unranking."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod
from unittest.mock import patch

import fifo_hybrid as hybrid
import fifo_queries as queries
from fifo_primitives import _batch_arcs, _jumps
from fifo_queries import enumerate_orders, position_bounds, position_profile, sample_order, unrank_order


def literal_orders(parents, edges, before=()):
    """Branch only on the order of fresh neighbors appended to the FIFO queue."""
    root = parents.index(-1)
    graph = [set() for _ in parents]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)

    def visit(queue, head, seen):
        if head < len(queue):
            fresh = graph[queue[head]] - seen
            for batch in permutations(fresh):
                yield from visit(queue + batch, head + 1, seen | fresh)
            return
        rank = {v: i for i, v in enumerate(queue)}
        if any(rank[u] >= rank[v] for u, v in before):
            return
        for v in queue[1:]:
            earlier = (u for u in graph[v] if rank[u] < rank[v])
            if max(earlier, key=rank.__getitem__) != parents[v]:
                return
        yield queue

    return set(visit((root,), 0, {root}))


def natural_posets(vertices):
    pairs = list(combinations(vertices, 2))
    for mask in range(1 << len(pairs)):
        relation = {p for i, p in enumerate(pairs) if mask >> i & 1}
        if all((x, z) in relation for x, y in relation for u, z in relation if y == u):
            yield relation


def respects(order, relation):
    rank = {v: i for i, v in enumerate(order)}
    return all(u not in rank or v not in rank or rank[u] < rank[v] for u, v in relation)


def check_projection(stats):
    def check_tree(first, root):
        paths = []
        for vertex in range(len(first)):
            path = [vertex]
            while path[-1] != root:
                path.append(first[path[-1]])
            paths.append(path[::-1])
        levels = [len(path) - 1 for path in paths]
        jumps = _jumps(first, levels)
        good, expected = [], set()
        for u, path in enumerate(paths):
            for v, other in enumerate(paths):
                pair = (u, v)
                if u == v or len(path) > len(other):
                    assert _batch_arcs(levels, jumps, [pair]) is None
                else:
                    good.append(pair)
                    arc = next((p for p in zip(path, other) if p[0] != p[1]), None)
                    local = {arc} if len(path) == len(other) else set()
                    assert _batch_arcs(levels, jumps, [pair]) == local
                    expected.update(local)
                stats["projected pairs checked against root paths"] += 1
        assert _batch_arcs(levels, jumps, good + good) == expected
        assert _batch_arcs(levels, jumps, good + [(root, root)]) is None
        stats["discovery trees checked for projection"] += 1

    for size in range(1, 9):
        for parents in product(*(range(v) for v in range(1, size))):
            check_tree((0, *parents), 0)
    # Two long paths require simultaneous jumps across power-of-two boundaries.
    # Reverse the labels so the root and the internal parents need not come first.
    first = [0, *range(17), 0, *range(18, 34)]
    last = len(first) - 1
    check_tree([last - p for p in reversed(first)], last)


def check_lower_bound(stats):
    for h in range(1, 5):
        for relation in natural_posets(range(h)):
            covers = [(x, y) for x, y in relation
                      if not any((x, z) in relation and (z, y) in relation for z in range(h))]
            parents = [-1, 0] + [0] * h + list(range(2, 2 + h))
            edges = [(v, p) for v, p in enumerate(parents) if p != -1]
            edges.extend((1, 2 + h + x) for x in range(h))
            edges.extend((2 + x, 2 + h + y) for x, y in covers)
            actual = len(literal_orders(parents, edges))
            extensions = sum(respects(order, relation) for order in permutations(range(h)))
            assert actual == factorial(h) * extensions, (h, relation, actual, extensions)
            stats["natural posets (1..4 elements)"] += 1
            stats["accepted reduction orders"] += actual


def later_neighbors(graph, order):
    active = list(graph)
    bags = [0] * len(graph)
    for v in order:
        neighbors = active[v]
        bags[v] = neighbors
        remaining = neighbors
        while remaining:
            bit = remaining & -remaining
            u = bit.bit_length() - 1
            active[u] = (active[u] | neighbors) & ~(bit | (1 << v))
            remaining ^= bit
    return bags


def check_fill(stats):
    n = 5
    pairs = tuple(combinations(range(n), 2))
    orders = tuple(permutations(range(n)))
    for mask in range(1 << len(pairs)):
        graph = [0] * n
        for i, (u, v) in enumerate(pairs):
            if mask >> i & 1:
                graph[u] |= 1 << v
                graph[v] |= 1 << u
        for z in range(n):
            # A universal target covers even edges beyond its BFS layer.
            augmented = [row | (1 << z) for row in graph]
            augmented[z] = (1 << n) - 1 - (1 << z)
            modified = {}
            for order in orders:
                old = later_neighbors(graph, order)
                tail = tuple(v for v in order if v != z) + (z,)
                if tail not in modified:
                    modified[tail] = later_neighbors(augmented, tail)
                new = modified[tail]
                assert all(not new[v] & ~(old[v] | (1 << z)) for v in tail[:-1]), (mask, order, z)
                increase = max(map(int.bit_count, new)) - max(map(int.bit_count, old))
                assert increase <= 1, (mask, order, z, increase)
                stats["graph/order/target fill checks"] += 1
                stats["fill checks attaining +1"] += increase == 1


def check_residuals(stats):
    groups = ((0, 1, 2), (3, 4, 5))
    for left, right in product(*(natural_posets(group) for group in groups)):
        arcs = left | right
        tuples = [a + b for a in permutations(groups[0]) for b in permutations(groups[1])
                  if respects(a + b, arcs)]
        for length in range(1, 7):
            for prefix, completions in Counter(t[:length] for t in tuples).items():
                remaining = tuple(v for group in groups for v in group if v not in prefix)
                extensions = sum(respects(order, arcs) for order in permutations(remaining))
                weight = prod(factorial(sum(v in remaining for v in group)) for group in groups)
                assert extensions * weight == completions * factorial(len(remaining)), (arcs, prefix)
                stats["residual prefix equalities"] += 1
                stats["residual count differs from completions"] += extensions != completions
        stats["pairs of three-element posets"] += 1


def check_residual_decoder(stats):
    # Group 2 is decoded before the root group. Its children may be removed
    # while their parent remains ranked. The only sibling arc is 0 -> 2.
    parents = (5, 5, 5, 2, 2, -1)
    edges = [(v, p) for v, p in enumerate(parents) if p != -1]
    before = ((0, 2),)
    truth = literal_orders(parents, edges, before)
    assert len(truth) == 6
    real_count = queries._count

    def measured_count(nodes, n, inactive=frozenset(), divisor=None):
        result = real_count(nodes, n, inactive, divisor)
        if divisor is not None:
            assert divisor == factorial(3) * factorial(2)
            remaining = set(range(len(parents))) - inactive
            expected = sum(respects(order, before) for order in permutations(remaining))
            assert result == expected and n == len(remaining), (inactive, result, expected)
            stats["production residual rank counts"] += 1
        return result

    with patch.object(queries, "_count", side_effect=measured_count):
        decoded = {tuple(unrank_order(parents, edges, i, before)) for i in range(len(truth))}
    assert decoded == truth
    stats["unequal-block decoder indices"] += len(decoded)


def check_hybrid(parents, edges, budgets, stats):
    expected = len(literal_orders(parents, edges))
    real_count = hybrid._count
    _, _, original = hybrid._prepare(parents, edges, (), None)
    symbols = [node.options for node in original]

    def count_from_scratch(nodes, n):
        assert n == len(parents) and [node.options for node in nodes] == symbols
        return real_count(nodes, n)

    for budget, signatures, rank_calls in budgets:
        with patch.object(hybrid, "_count", side_effect=count_from_scratch) as ranked, \
             patch.object(hybrid, "_fixed_relations", wraps=hybrid._fixed_relations) as fixed:
            actual = hybrid.adaptive_count(parents, edges, state_budget=budget)
        assert (actual, fixed.call_count, ranked.call_count) == (expected, signatures, rank_calls), budget
        stats["hybrid budget trials"] += 1
        if rank_calls:
            reason = "after pinning" if signatures else "before pinning"
            stats[f"rank restarts {reason}"] += 1


def check_queries(stats):
    # Target 1 in this fan attains positions 2 and 4, skipping 3.
    parents = (-1, 4, 3, 0, 0)
    edges = ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3))
    truth = literal_orders(parents, edges)
    assert truth == {(0, 4, 1, 3, 2), (0, 3, 2, 4, 1)}
    assert position_bounds(parents, edges, 1) == (2, 4)
    assert position_profile(parents, edges, 1) == [0, 0, 1, 0, 1]
    actual = list(map(tuple, enumerate_orders(parents, edges)))
    assert len(actual) == len(truth) and set(actual) == truth
    decoded = []
    for i in range(len(truth)):
        with patch("fifo_queries.randbelow", return_value=i) as draw:
            sampled = sample_order(parents, edges)
        draw.assert_called_once_with(len(truth))
        assert sampled == unrank_order(parents, edges, i)
        decoded.append(tuple(sampled))
    assert set(decoded) == truth
    with patch("fifo_queries.randbelow") as draw:
        assert sample_order(parents, edges, [(1, 1)]) is None
    draw.assert_not_called()
    stats["position-gap fixtures"] += 1
    stats["forced sampler indices"] += len(decoded)
    check_hybrid(parents, edges, [(0, 0, 1), (23, 0, 1), (24, 1, 1), (68, 2, 1), (160, 2, 0)], stats)

    bipartite = [(a, b) for a in (0, 4) for b in (1, 2, 3)]
    parents = (-1, 0, 0, 0, 3)
    truth = literal_orders(parents, bipartite)
    first_order = (1, 2, 3, 0, 4)
    second_order = (2, 1, 3, 0, 4)
    decodings = []
    for elimination in (first_order, second_order):
        decoded = [tuple(unrank_order(parents, bipartite, i, elimination=elimination))
                   for i in range(len(truth))]
        assert set(decoded) == truth
        decodings.append(decoded)
    assert decodings[0][0] != decodings[1][0]
    stats["width-two order-dependent index checks"] += sum(map(len, decodings))

    # After one discovery signature has contributed positive weight, the next
    # can exhaust the subset budget. A full restart then counts both signatures.
    check_hybrid((*parents, 1), bipartite + [(1, 5)],
                 [(25, 0, 1), (26, 2, 1), (52, 2, 1), (53, 2, 0)], stats)


def main():
    stats = Counter()
    for before in ((), ((1, 0),)):
        try:
            hybrid.adaptive_count((-1, 0), [(0, 1)], before, state_budget=-1)
        except ValueError:
            stats["invalid budgets rejected"] += 1
        else:
            raise AssertionError("negative budget accepted")
    check_lower_bound(stats)
    check_projection(stats)
    check_fill(stats)
    check_residuals(stats)
    check_residual_decoder(stats)
    check_queries(stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
