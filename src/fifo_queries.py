"""Precedence, position profiles and exact generation for FIFO last-in search."""

from collections import defaultdict
from itertools import product
from math import factorial, prod
from secrets import randbelow

from fifo_primitives import _batch_arcs, _graph, _jumps, _layers, _tree_fifo
from fifo_width_decision import _accept, _acyclic, _subset_states, _witness
from fifo_width_model import HIT, _Node
from fifo_width_term import Step, _eliminate, ordered_term
from fifo_width_two import _count


class _Comparison:
    """A relation-only edge on an equal-distance layer; it never discovers a vertex."""

    def __init__(self, step, pair, base=None):
        self.step = step
        self.pair = pair
        self.slots = tuple(step.bag.index(v) for v in pair)
        self.base = base
        self.options = (False,) if base is None else (False, True)

    def records(self, reverse, marker, children):
        i, j = self.slots[::-1] if reverse else self.slots
        for row, done in children[0]:
            hit = (row[i] & 3) == 1 and (row[j] & 3) == 2
            yield row, done | (HIT if hit else 0)

    def counters(self, reverse, children):
        # pair = (other, target). Its forward orientation contributes one predecessor.
        weight = self.base if self.base is not None and not reverse else 1
        return children[0], weight


def _prepare(parents, edges, before, elimination, target=None, encode_counts=True):
    root, neighbors = _graph(parents, edges)
    n = len(parents)
    if target is not None and not 0 <= target < n:
        raise ValueError("target outside graph")
    depth, _, prior = _layers(root, neighbors)
    graph = {(u, v) for u, row in enumerate(neighbors) for v in row if u < v}
    labels = defaultdict(list)
    feasible = all(p == -1 or depth[p] <= depth[v] for v, p in enumerate(parents))
    for u, v in set(before):
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("precedence endpoint outside graph")
        if u == v or depth[u] > depth[v]:
            feasible = False
        elif depth[u] == depth[v]:
            labels[min(u, v), max(u, v)].append(((u, v), None))
    augmented = graph.union(labels)
    if elimination is None:
        adjacency = [set(row) for row in neighbors]
        for u, v in labels:
            adjacency[u].add(v)
            adjacency[v].add(u)
        order, _ = _eliminate(adjacency)
        elimination = [v for v, _ in order]
    else:
        elimination = tuple(elimination)
        if len(elimination) != n or set(elimination) != set(range(n)):
            raise ValueError("expected an elimination permutation of the vertices")
    if not feasible:
        return root, depth, ()
    if target is not None:
        base = factorial(n) + 1 if encode_counts else 1
        elimination = [v for v in elimination if v != target] + [target]
        for v in range(n):
            if v != target and depth[v] == depth[target]:
                edge = min(v, target), max(v, target)
                augmented.add(edge)
                labels[edge].append(((v, target), base))
    steps = ordered_term(n, augmented, elimination)
    nodes, tops = [], []
    for step in steps:
        children = tuple(tops[i] for i in step.children)
        if step.op != "edge" or step.item in graph:
            derived = Step(step.op, step.bag, children, step.item)
            nodes.append(_Node(derived, [nodes[i].step.bag for i in children], parents, depth, prior, root))
            children = (len(nodes) - 1,)
        if step.op == "edge":
            for pair, base in labels.get(step.item, ()):
                nodes.append(_Comparison(Step("comparison", step.bag, children, pair), pair, base))
                children = (len(nodes) - 1,)
        tops.append(children[0])
    return root, depth, nodes if all(node.options for node in nodes) else ()


def constrained_count(parents, edges, before=(), elimination=None):
    """With no elimination supplied, the active comparison-augmented graph must have width <=2."""
    _, _, nodes = _prepare(parents, edges, before, elimination)
    return _count(nodes, len(parents)) if nodes else 0


def constrained_order(parents, edges, before=(), elimination=None):
    root, _, nodes = _prepare(parents, edges, before, elimination)
    trace = _accept(nodes, True) if nodes else None
    return None if trace is None else _witness(nodes, parents, root, trace)


def position_profile(parents, edges, target, before=(), elimination=None):
    """Entry i counts orders placing target at zero-based visit position i."""
    _, depth, nodes = _prepare(parents, edges, before, elimination, target)
    n = len(parents)
    values = [0] * n
    if nodes:
        packed = _count(nodes, n)
        base = factorial(n) + 1
        start = sum(d < depth[target] for d in depth)
        for i in range(start, start + depth.count(depth[target])):
            packed, values[i] = divmod(packed, base)
        if packed:
            raise ArithmeticError("position outside target layer")
    return values


def position_bounds(parents, edges, target, before=(), elimination=None):
    """Earliest and latest feasible zero-based position, or None for an empty family."""
    _, depth, nodes = _prepare(parents, edges, before, elimination, target, encode_counts=False)
    tables = {}
    for number, node in enumerate(nodes):
        children = [tables.pop(i) for i in node.step.children]
        table = {}
        for parts in product(*children):
            counts = tuple(part[0] for part in parts)
            histories = tuple(part[1] for part in parts)
            lo = sum(child[part][0] for child, part in zip(children, parts))
            hi = sum(child[part][1] for child, part in zip(children, parts))
            for symbol in node.options:
                counted = node.counters(symbol, counts)
                if counted is None:
                    continue
                key = (tuple(c & 1 for c in counted[0]), _subset_states(node, symbol, histories))
                shift = int(isinstance(node, _Comparison) and node.base is not None and not symbol)
                bounds = lo + shift, hi + shift
                old = table.get(key)
                table[key] = bounds if old is None else (min(bounds[0], old[0]), max(bounds[1], old[1]))
        if not table:
            return None
        tables[number] = table
    if not nodes:
        return None
    feasible = [bounds for (_, histories), bounds in table.items() if _acyclic(histories)]
    if not feasible:
        return None
    offset = sum(d < depth[target] for d in depth)
    return offset + min(x for x, _ in feasible), offset + max(y for _, y in feasible)


def _fixed_relations(nodes, parents, depth, root):
    first = [root] * len(parents)
    incoming = [[] for _ in parents]
    prior = [[] for _ in parents]
    pairs = []
    for node in nodes:
        if node.step.op == "comparison":
            pairs.append(node.pair)
        if node.step.op != "edge":
            continue
        u, v = node.vertices
        if node.horizontal:
            if node.options[0]:
                u, v = v, u
            pairs.append((u, v))
        else:
            prior[v].append(u)
            if node.options[0]:
                first[v] = u
        incoming[v].append(u)
    for v, p in enumerate(parents):
        if v != root:
            pairs.append((p, v))
            pairs.extend((u, p) for u in incoming[v] if u != p)
            pairs.extend((first[v], u) for u in prior[v] if u != first[v])
    return first, _batch_arcs(depth, _jumps(first, depth), pairs)


def _decode(nodes, parents, depth, root, index):
    n = len(parents)
    for node in nodes:
        if len(node.options) == 2:
            left, right = node.options
            node.options = (left,)
            block = _count(nodes, n)
            if index >= block:
                index -= block
                node.options = (right,)
    first, arcs = _fixed_relations(nodes, parents, depth, root)
    if arcs is None:
        raise ArithmeticError("empty decoration interval")
    groups = [set() for _ in parents]
    needs = [set() for _ in parents]
    for u, v in arcs:
        needs[v].add(u)
    for v, p in enumerate(first):
        if v != root:
            groups[p].add(v)
    weight = prod(factorial(len(g)) for g in groups)
    remaining_weight = weight
    used = {root}
    priority = []
    for group in groups:
        while group:
            remaining_weight //= len(group)
            choices = sorted(v for v in group if needs[v] <= used)
            if not choices:
                raise ArithmeticError("cyclic decoration selected")
            for v in choices[:-1]:
                inactive = used | {v}
                m = n - len(inactive)
                extensions = _count(nodes, m, inactive, divisor=weight)
                block = extensions * remaining_weight // factorial(m)
                if index < block:
                    break
                index -= block
            else:
                v = choices[-1]
            group.remove(v)
            used.add(v)
            priority.append(v)
    if index:
        raise ArithmeticError("unranking failed to exhaust the input index")
    return _tree_fifo(root, first, priority)


def unrank_order(parents, edges, index, before=(), elimination=None):
    """Zero-based bijection in decoration and sibling order, for a fixed elimination order."""
    root, depth, nodes = _prepare(parents, edges, before, elimination)
    total = _count(nodes, len(parents)) if nodes else 0
    if not 0 <= index < total:
        raise IndexError("FIFO order index outside the feasible family")
    return _decode(nodes, parents, depth, root, index)


def sample_order(parents, edges, before=(), elimination=None):
    """Uniform on distinct FIFO vertex orders; return None when the family is empty."""
    root, depth, nodes = _prepare(parents, edges, before, elimination)
    total = _count(nodes, len(parents)) if nodes else 0
    return _decode(nodes, parents, depth, root, randbelow(total)) if total else None


def enumerate_orders(parents, edges, before=(), elimination=None):
    """Duplicate-free enumeration with FPT delay in the supplied augmented width."""
    root, depth, nodes = _prepare(parents, edges, before, elimination)
    if not nodes or _accept(nodes, False) is None:
        return
    branching = [node for node in nodes if len(node.options) == 2]
    # Each stack entry carries the next branch of one decoration coordinate.
    path = [0]
    while path:
        i = len(path) - 1
        if i == len(branching):
            first, arcs = _fixed_relations(nodes, parents, depth, root)
            groups = [[] for _ in parents]
            needs = [set() for _ in parents]
            for v, parent in enumerate(first):
                if v != root:
                    groups[parent].append(v)
            for u, v in arcs:
                needs[v].add(u)
            group_at = [group for group in groups for _ in group]
            prefix, used = [], set()
            choices = [iter(group_at[0])] if group_at else []
            if not choices:
                yield [root]
            while choices:
                v = next(choices[-1], None)
                if v is None:
                    choices.pop()
                    if prefix:
                        used.remove(prefix.pop())
                elif v not in used and needs[v] <= used:
                    prefix.append(v)
                    used.add(v)
                    if len(prefix) == len(group_at):
                        yield _tree_fifo(root, first, prefix)
                        used.remove(prefix.pop())
                    else:
                        choices.append(iter(group_at[len(prefix)]))
            path.pop()
        elif path[-1] == 2:
            branching[i].options = (False, True)
            path.pop()
        else:
            branching[i].options = (bool(path[-1]),)
            path[-1] += 1
            if _accept(nodes, False) is not None:
                path.append(0)
