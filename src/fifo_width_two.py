"""Exact FIFO last-in counts on partial 2-trees using a bounded-width rank DP."""

from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, factorial

from fifo_width_decision import width_two_order, width_two_recognize
from fifo_width_model import HIT, SIBLINGS, _compile
from fifo_rank_dp import combine


def _rank_table(nodes, q, inactive=frozenset()):
    tables = {}
    for number, node in enumerate(nodes):
        step = node.step
        children = [tables.pop(i) for i in step.children]
        table = defaultdict(int)
        values = range(q) if step.op == "forget" and step.item not in inactive else (None,)

        @cache
        def transition(symbol, marker, states):
            return frozenset(node.records(symbol, marker, states))

        for entries in product(*(child.items() for child in children)):
            counts = tuple(key[0] for key, _ in entries)
            summaries = tuple(key[1] for key, _ in entries)
            ways = 1
            for _, value in entries:
                ways *= value
            for symbol in node.options:
                counted = node.counters(symbol, counts)
                if counted is None:
                    continue
                slots, weight = counted
                for rank in values:
                    summary = combine(transition, symbol, rank, summaries)
                    table[slots, summary] += ways * weight
        transition.cache_clear()
        if not table:
            return 0
        tables[number] = table
    valid = (value for (_, summary), value in table.items()
             if all(((), SIBLINGS | HIT) not in state for state in summary.violations))
    return sum(valid)


def width_two_count(parents, edges):
    """Return the exact count. Accept an arbitrary root; reject treewidth >2."""
    _, nodes = _compile(parents, edges)
    if not nodes:
        return 0
    n = len(parents)
    return _count(nodes, n)


def _count(nodes, n, inactive=frozenset(), divisor=None):
    """n is the number of active rank-bearing vertices; all factorial weights remain."""
    start = 1 if n else 0
    total = sum((-1) ** (n - q) * comb(n, q) * _rank_table(nodes, q, inactive)
                for q in range(start, n + 1))
    result, remainder = divmod(total, factorial(n) if divisor is None else divisor)
    if remainder or result < 0:
        raise ArithmeticError("inconsistent FIFO inclusion-exclusion")
    return result
