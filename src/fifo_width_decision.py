"""Finite-state FIFO recognition on partial 2-trees using a source in every subset."""

from functools import cache
from itertools import product

from fifo_primitives import _batch_arcs, _jumps, _tree_fifo, _linear_extension
from fifo_width_model import HIT, SIBLINGS, _compile


def _subset_states(node, symbol, children):
    """For fixed D and S, aggregate all X and the possible marked target t in X."""
    ranked = node.step.op == "forget"

    @cache
    def move(mark, states):
        return frozenset(node.records(symbol, mark, states))

    @cache
    def targets(in_x, target_here, parts):
        # One fixed target choice. Either use no s, or exactly one s in X.
        base = tuple(part[0] for part in parts)
        mark = 2 if target_here else 0
        sources = set()
        if in_x:
            sources.update(move(mark | 1, base))
        for i, part in enumerate(parts):
            sources.update(move(mark, base[:i] + (part[1],) + base[i + 1:]))
        return move(mark, base), frozenset(sources)

    subsets = set()
    for parts in product(*children):
        # X is now fixed in each child. Keep a separate outcome for each target.
        no_target_below = tuple(part[0] for part in parts)
        for in_x in ((False, True) if ranked else (False,)):
            no_target = targets(in_x, False, no_target_below)
            with_target = set()
            if in_x:
                with_target.add(targets(True, True, no_target_below))
            for i, (_, alternatives) in enumerate(parts):
                for target in alternatives:
                    selected = no_target_below[:i] + (target,) + no_target_below[i + 1:]
                    with_target.add(targets(in_x, False, selected))
            subsets.add((no_target, frozenset(with_target)))
    return frozenset(subsets)


def _acyclic(subsets):
    accepted = ((), SIBLINGS | HIT)
    return all(not targets or any(accepted not in one_source for _, one_source in targets)
               for _, targets in subsets)


def _accept(nodes, construct):
    tables = {}
    for number, node in enumerate(nodes):
        children = [tables.pop(i) for i in node.step.children]
        table = {}
        for parts in product(*children):
            counts = tuple(part[0] for part in parts)
            histories = tuple(part[1] for part in parts)
            for symbol in node.options:
                counted = node.counters(symbol, counts)
                if counted is not None:
                    # Only the bit for existence of a D parent enters the decision.
                    slots = tuple(c & 1 for c in counted[0])
                    key = (slots, _subset_states(node, symbol, histories))
                    if key not in table:
                        below = tuple(child[part] for child, part in zip(children, parts)) if construct else ()
                        table[key] = (number, symbol, below) if construct else True
        if not table:
            return None
        tables[number] = table

    for (_, subsets), trace in table.items():
        # Every nonempty X needs at least one t without an incoming R arc from X.
        if _acyclic(subsets):
            return trace
    return None


def width_two_recognize(parents, edges):
    """Decide existence with finite bag states, independent of graph size and depth."""
    _, nodes = _compile(parents, edges)
    return bool(nodes) and _accept(nodes, False) is not None


def width_two_order(parents, edges):
    """Reconstruct an accepting edge decoration and topologically order its siblings."""
    root, nodes = _compile(parents, edges)
    if not nodes:
        return None
    trace = _accept(nodes, True)
    if trace is None:
        return None
    return _witness(nodes, parents, root, trace)


def _witness(nodes, parents, root, trace):
    n = len(parents)
    first = [root] * n
    preceding = [[] for _ in parents]
    incoming = [[] for _ in parents]
    pairs = []
    levels = [0] * n
    stack = [trace]
    while stack:
        number, symbol, below = stack.pop()
        stack.extend(below)
        node = nodes[number]
        if node.step.op == "comparison":
            pairs.append(node.pair[::-1] if symbol else node.pair)
            continue
        if node.step.op != "edge":
            continue
        levels = node.depth
        u, v = node.vertices
        if node.horizontal:
            if symbol:
                u, v = v, u
            pairs.append((u, v))
        else:
            preceding[v].append(u)
            if symbol:
                first[v] = u
        incoming[v].append(u)
    for v, p in enumerate(parents):
        if p != -1:
            pairs.append((p, v))
            pairs.extend((first[v], u) for u in preceding[v] if u != first[v])
            pairs.extend((u, p) for u in incoming[v] if u != p)
    arcs = _batch_arcs(levels, _jumps(first, levels), pairs)
    top = None if arcs is None else _linear_extension(n, arcs)
    if top is None:
        raise ArithmeticError("an accepting decoration gave inconsistent sibling constraints")
    return _tree_fifo(root, first, top)
