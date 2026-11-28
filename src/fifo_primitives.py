"""Common graph, tree and FIFO primitives for the search-order solvers."""


def _ancestor_order(parents):
    children = [[] for _ in parents]
    order = []
    for v, p in enumerate(parents):
        if p == -1:
            order.append(v)
        elif 0 <= p < len(parents):
            children[p].append(v)
        else:
            raise ValueError("parent outside forest")
    for v in order:
        order.extend(children[v])
    if len(order) != len(parents):
        raise ValueError("parent array is not a forest")
    return order


def _graph(parents, edges):
    roots = [v for v, p in enumerate(parents) if p == -1]
    if len(roots) != 1:
        raise ValueError("expected exactly one tree root")
    root = roots[0]
    _ancestor_order(parents)
    n = len(parents)
    neighbors = [set() for _ in parents]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("invalid undirected edge")
        neighbors[u].add(v)
        neighbors[v].add(u)
    if any(p != -1 and p not in neighbors[v] for v, p in enumerate(parents)):
        raise ValueError("the graph must contain every tree edge")
    return root, neighbors


def _linear_extension(n, pairs):
    outgoing = [[] for _ in range(n)]
    degree = [0] * n
    for u, v in pairs:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("comparison outside tree")
        outgoing[u].append(v)
        degree[v] += 1
    order = [v for v, d in enumerate(degree) if not d]
    for u in order:
        for v in outgoing[u]:
            degree[v] -= 1
            if not degree[v]:
                order.append(v)
    return order if len(order) == n else None


def _batch_arcs(level, jumps, comparisons):
    arcs = set()
    for u, v in comparisons:
        if u == v or level[u] > level[v]:
            return None
        if level[u] < level[v]:
            continue
        # Equal-depth vertices compare as the two children of their LCA.
        arcs.add(_split_children(u, v, jumps))
    return arcs


def _split_children(u, v, jumps):
    """Children of the LCA leading to two distinct, equal-depth vertices."""
    for jump in reversed(jumps):
        if jump[u] != jump[v]:
            u, v = jump[u], jump[v]
    return u, v


def _layers(root, neighbors):
    n = len(neighbors)
    level = [-1] * n
    level[root] = 0
    queue = [root]
    for u in queue:
        for v in neighbors[u]:
            if level[v] == -1:
                level[v] = level[u] + 1
                queue.append(v)
    prior = [tuple(u for u in row if level[u] < level[v]) for v, row in enumerate(neighbors)]
    return level, queue, prior


def _jumps(first, level):
    jumps = [first]
    for _ in range(1, max(level).bit_length()):
        row = jumps[-1]
        jumps.append(tuple(row[row[v]] for v in range(len(first))))
    return jumps


def _tree_fifo(root, first, top):
    children = [[] for _ in first]
    for v in top:
        if v != root:
            children[first[v]].append(v)
    order = [root]
    for u in order:
        order.extend(children[u])
    return order
