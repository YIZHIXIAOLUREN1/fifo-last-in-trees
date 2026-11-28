"""Count a concrete nested diamond by legal queue batches and by discovery trees."""

from functools import cache
from itertools import permutations, product

from fifo_hybrid import adaptive_count


def count_layer_queues(neighbors, root, parents):
    depth = {root: 0}
    queue = [root]
    for u in queue:
        for v in neighbors[u]:
            if v not in depth:
                depth[v] = depth[u] + 1
                queue.append(v)
    before = [set() for _ in parents]
    for v, p in enumerate(parents):
        if v != root:
            before[p].update(u for u in neighbors[v] if depth[u] < depth[v] and u != p)

    def legal_batch(group):
        for order in permutations(group):
            remaining = set(group)
            for v in order:
                if before[v] & remaining:
                    break
                remaining.remove(v)
            else:
                yield order

    @cache
    def visit(previous):
        groups = []
        batch = {}
        for u in previous:
            fresh = sorted(v for v in neighbors[u] if depth[v] > depth[u] and v not in batch)
            if fresh:
                batch.update((v, len(groups)) for v in fresh)
                groups.append(fresh)
        if not groups:
            return 1
        if any(batch[u] > batch[v] for v in batch for u in before[v]):
            return 0
        return sum(visit(tuple(v for group in blocks for v in group))
                   for blocks in product(*(legal_batch(group) for group in groups)))

    total = visit((root,))
    return total, visit.cache_info().currsize


def main():
    n, edges = 2, [(0, 1)]
    for level, expected in enumerate((1, 6, 181440), 1):
        new = []
        for u, v in edges:
            for _ in range(2):
                new.extend(((u, n), (n, v)))
                n += 1
        edges = new
        neighbors = [set() for _ in range(n)]
        for u, v in edges:
            neighbors[u].add(v)
            neighbors[v].add(u)
        queue, seen = [0], {0}
        for v in queue:
            fresh = sorted(set(neighbors[v]) - seen)
            queue.extend(fresh)
            seen.update(fresh)
        index = {v: i for i, v in enumerate(queue)}
        parents = tuple(-1 if v == 0 else max((u for u in neighbors[v] if index[u] < index[v]),
                                              key=index.__getitem__) for v in range(n))
        total, states = count_layer_queues(neighbors, 0, parents)
        exact = adaptive_count(parents, edges)
        if total != expected or exact != total:
            raise AssertionError((level, total, exact))
        print(f"level={level} vertices={n} edges={len(edges)} queue_states={states} FIFO_orders={total}")


if __name__ == "__main__":
    main()
