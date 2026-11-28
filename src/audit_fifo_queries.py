"""Black-box comparison with permutations replayed in a literal graph queue."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random
from fifo_hybrid import adaptive_count

from fifo_queries import (constrained_count, constrained_order, enumerate_orders, position_bounds,
                          position_profile, sample_order, unrank_order)


def queue_families(n, edges, root):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    families = defaultdict(set)
    for tail in permutations(v for v in range(n) if v != root):
        order = (root, *tail)
        rank = {v: i for i, v in enumerate(order)}
        seen, queue = {root}, [root]
        for u in queue:
            new = sorted(adj[u] - seen, key=rank.__getitem__)
            seen.update(new)
            queue.extend(new)
        if tuple(queue) == order:
            parents = tuple(-1 if v == root else max((u for u in adj[v] if rank[u] < rank[v]),
                                                       key=rank.__getitem__) for v in range(n))
            families[parents].add(order)
    return families


def check(parents, edges, before, family, elimination, stats):
    valid = {s for s in family if all(s.index(a) < s.index(b) for a, b in before)}
    args = (parents, edges, before, elimination)
    count = constrained_count(*args)
    assert adaptive_count(*args) == len(valid), args
    order = constrained_order(*args)
    assert count == len(valid) and (tuple(order) in valid if order else not valid), (args, valid, count, order)
    assigned = {tuple(unrank_order(parents, edges, i, before, elimination)) for i in range(count)}
    assert assigned == valid, (args, assigned, valid)
    generated = list(map(tuple, enumerate_orders(*args)))
    assert len(generated) == len(valid) and set(generated) == valid, (args, generated)
    for target in range(len(parents)):
        positions = Counter(s.index(target) for s in valid)
        bounds = (min(positions), max(positions)) if positions else None
        assert position_bounds(parents, edges, target, before, elimination) == bounds, (args, target)
        assert position_profile(parents, edges, target, before, elimination) == [
            positions[i] for i in range(len(parents))], (args, target)
    stats["families queried"] += 1
    stats["empty families"] += not valid
    stats["positions queried"] += len(parents)
    stats["distinct indices decoded"] += count


def trees(n, edges, root):
    rows = [set() for _ in range(n)]
    for a, b in edges:
        rows[a].add(b)
        rows[b].add(a)
    for p in product(*[(-1,) if v == root else sorted(row) for v, row in enumerate(rows)]):
        reached = {root}
        for _ in range(n):
            reached.update(v for v in range(n) if p[v] in reached)
        if len(reached) == n:
            yield p


def main():
    stats = Counter()
    rng = Random(20261128)
    for n in range(1, 5):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            for root in range(n):
                truth = queue_families(n, edges, root)
                for p in trees(n, edges, root):
                    order = list(range(n))
                    rng.shuffle(order)
                    before = [] if n == 1 else [tuple(rng.sample(range(n), 2)) for _ in range(rng.randrange(4))]
                    check(p, edges, before, truth[p], order, stats)
    # Unequal child batch sizes for different discovery trees, remote root,
    # relation-only edges, exact repetitions, cycles, and reversed BFS layers.
    edges = [(a, b) for a in (0, 4) for b in (1, 2, 3)] + [(1, 5)]
    p = (-1, 0, 0, 0, 3, 1)
    truth = queue_families(6, edges, 0)[p]
    for before in ((), ((1, 2),), ((2, 1),), ((4, 5),), ((5, 4),), ((5, 0),), ((3, 3),),
                   ((1, 2), (1, 2)), ((1, 2), (2, 1))):
        check(p, edges, before, truth, (5, 3, 2, 1, 0, 4), stats)
    fan = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3)]
    fp = (-1, 4, 3, 0, 0)
    fan_family = queue_families(5, fan, 0)[fp]
    assert fan_family == {(0, 4, 1, 3, 2), (0, 3, 2, 4, 1)}
    check(fp, fan, (), fan_family, None, stats)
    assert position_profile(fp, fan, 1) == [0, 0, 1, 0, 1]
    assert tuple(sample_order(p, edges)) in truth and sample_order(p, edges, [(5, 0)]) is None
    for outside in (-1, len(truth)):
        try:
            unrank_order(p, edges, outside)
        except IndexError:
            continue
        raise AssertionError("out-of-range index was accepted")
    print(dict(stats))


if __name__ == "__main__":
    main()
