"""Build a nice tree decomposition of a connected partial 2-tree."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True, slots=True)
class Step:
    op: str
    bag: tuple[int, ...]
    children: tuple[int, ...] = ()
    item: int | tuple[int, int] | None = None


def _adjacency(n, edges):
    if n < 1:
        raise ValueError("expected at least one vertex")
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("expected edges between distinct vertices in range")
        neighbors[u].add(v)
        neighbors[v].add(u)

    seen = {0}
    visit = [0]
    for v in visit:
        for u in neighbors[v] - seen:
            seen.add(u)
            visit.append(u)
    if len(seen) != n:
        raise ValueError("expected a connected graph")
    return neighbors


def _eliminate(neighbors):
    active = [row.copy() for row in neighbors]
    queued = [len(row) <= 2 for row in active]
    ready = deque(v for v, selected in enumerate(queued) if selected)
    order = []
    position = [0] * len(active)
    while ready:
        v = ready.popleft()
        later = tuple(sorted(active[v]))
        position[v] = len(order)
        order.append((v, later))
        # Replacing a degree-two vertex by the edge between its neighbors
        # is a minor operation. The surviving vertices' degrees never increase.
        if len(later) == 2:
            u, w = later
            active[u].add(w)
            active[w].add(u)
        for u in later:
            active[u].remove(v)
            if not queued[u] and len(active[u]) <= 2:
                queued[u] = True
                ready.append(u)
        active[v].clear()
    if len(order) != len(active):
        raise ValueError("graph has treewidth greater than two")
    return order, position


def width_two_term(n, edges) -> list[Step]:
    """Return width-two steps in child-before-parent order, with an empty root.

    Vertex labels range from 0 to n-1. Each original edge has one edge step.
    Every vertex is forgotten once, though it may be introduced on several
    branches. Repeated entries for an undirected edge denote the same edge.
    """
    neighbors = _adjacency(n, edges)
    order, position = _eliminate(neighbors)
    return _term(neighbors, order, position)


def ordered_term(n, edges, elimination):
    """Build a nice decomposition for a supplied elimination permutation."""
    neighbors = _adjacency(n, edges)
    elimination = tuple(elimination)
    if len(elimination) != n or set(elimination) != set(range(n)):
        raise ValueError("expected an elimination permutation of the vertices")
    active = [row.copy() for row in neighbors]
    position = [0] * n
    order = []
    for i, v in enumerate(elimination):
        position[v] = i
        later = tuple(sorted(active[v]))
        order.append((v, later))
        for u, w in combinations(later, 2):
            active[u].add(w)
            active[w].add(u)
        for u in later:
            active[u].remove(v)
    return _term(neighbors, order, position)


def _term(neighbors, order, position):
    pending = [[] for _ in neighbors]
    steps = []

    def append(op, bag, children=(), item=None):
        steps.append(Step(op, bag, children, item))
        return len(steps) - 1

    def extend_bag(index, bag):
        current = steps[index].bag
        for v in bag:
            if v not in current:
                current = tuple(sorted((*current, v)))
                index = append("introduce", current, (index,), v)
        return index

    for v, later in order:
        bag = tuple(sorted((*later, v)))
        branches = pending[v]
        if not branches:
            branches = [append("leaf", ())]
        top = extend_bag(branches[0], bag)
        for branch in branches[1:]:
            branch = extend_bag(branch, bag)
            top = append("join", bag, (top, branch))
        for u in later:
            if u in neighbors[v]:
                top = append("edge", bag, (top,), (min(v, u), max(v, u)))
        top = append("forget", later, (top,), v)
        if later:
            # The first surviving neighbor to be eliminated carries the whole
            # boundary in its bag, as the elimination joined that boundary.
            parent = min(later, key=position.__getitem__)
            pending[parent].append(top)
    return steps
