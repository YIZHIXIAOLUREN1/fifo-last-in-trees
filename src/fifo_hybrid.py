"""A budgeted discovery-tree shortcut for exact counts; falls back to the rank table."""

from itertools import product
from math import factorial, prod

from fifo_queries import _fixed_relations, _prepare
from fifo_width_two import _count


def _sibling_factor(children, arcs, budget):
    if not arcs:
        return factorial(children), 1
    involved = sorted({v for pair in arcs for v in pair})
    k = len(involved)
    if k >= budget.bit_length() or k * (1 << k) > budget:
        return None
    masks = [0] * k
    index = {v: i for i, v in enumerate(involved)}
    for u, v in arcs:
        masks[index[v]] |= 1 << index[u]
    dp = [0] * (1 << k)
    dp[0] = 1
    for used, ways in enumerate(dp):
        if ways:
            for i, need in enumerate(masks):
                bit = 1 << i
                if not used & bit and not need & ~used:
                    dp[used | bit] += ways
    return dp[-1] * (factorial(children) // factorial(k)), k * len(dp)


def adaptive_count(parents, edges, before=(), elimination=None, *, state_budget=None):
    """Count exactly; state_budget caps just the optional subset-DP work."""
    if state_budget is not None and (not isinstance(state_budget, int) or state_budget < 0):
        raise ValueError("expected a nonnegative integer state budget")
    root, depth, nodes = _prepare(parents, edges, before, elimination)
    if not nodes:
        return 0
    n = len(parents)
    size = n + sum(node.step.op in ("edge", "comparison") for node in nodes)
    budget = (size + 1) ** 3
    if state_budget is not None:
        budget = min(budget, state_budget)
    if budget == 0:
        return _count(nodes, n)
    original = [node.options for node in nodes]
    discovered_by = [[] for _ in parents]
    horizontal = []
    for node in nodes:
        if node.step.op == "edge":
            if node.horizontal:
                horizontal.append(node)
            elif True in node.options:
                discovered_by[node.vertices[1]].append(node)
    pools = [row for v, row in enumerate(discovered_by) if v != root]
    # Per signature the split-child computation is quasilinear in input size.
    candidates = prod(map(len, pools)) * prod(len(node.options) for node in horizontal)
    if candidates * size > budget:
        return _count(nodes, n)
    orientation_choices = [node.options for node in horizontal]
    total = 0
    for selected in product(*pools):
        for row, choice in zip(pools, selected):
            for node in row:
                node.options = (node is choice,)
        for directions in product(*orientation_choices):
            for node, direction in zip(horizontal, directions):
                node.options = (direction,)
            first, arcs = _fixed_relations(nodes, parents, depth, root)
            if arcs is None:
                continue
            children = [0] * n
            local = [[] for _ in parents]
            for v in range(n):
                if v != root:
                    children[first[v]] += 1
            for u, v in arcs:
                local[first[u]].append((u, v))
            weight = 1
            for d, pairs in zip(children, local):
                result = _sibling_factor(d, pairs, budget)
                if result is None:
                    for node, options in zip(nodes, original):
                        node.options = options
                    return _count(nodes, n)
                factor, cost = result
                budget = max(0, budget - cost)
                weight *= factor
                if not weight:
                    break
            total += weight
    return total
