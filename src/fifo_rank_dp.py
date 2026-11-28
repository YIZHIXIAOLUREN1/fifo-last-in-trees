"""Extremal ranks for binary marked-tree automata on terms of arity at most two."""

from dataclasses import dataclass
from typing import Hashable


@dataclass(frozen=True)
class Summary:
    unmarked: Hashable
    first_maximum: frozenset
    second_minimum: frozenset
    violations: frozenset


def combine(transition, symbol, value, children):
    """Combine summaries without access to any underlying ranks or decorations."""
    unmarked = tuple(child.unmarked for child in children)
    first, second, bad = {}, {}, set()

    def substitute(index, state, marker=0):
        return transition(symbol, marker, (*unmarked[:index], state, *unmarked[index + 1:]))

    def add_first(state, rank):
        first[state] = max(first.get(state, rank), rank)

    def add_second(state, rank):
        second[state] = min(second.get(state, rank), rank)

    if value is not None:
        add_first(transition(symbol, 1, unmarked), value)
        add_second(transition(symbol, 2, unmarked), value)
        bad.add(transition(symbol, 3, unmarked))

    for index, child in enumerate(children):
        for state, rank in child.first_maximum:
            add_first(substitute(index, state), rank)
            if value is not None and rank >= value:
                bad.add(substitute(index, state, 2))
        for state, rank in child.second_minimum:
            add_second(substitute(index, state), rank)
            if value is not None and value >= rank:
                bad.add(substitute(index, state, 1))
        bad.update(substitute(index, state) for state in child.violations)

    if len(children) == 2:
        for first_index, second_index in ((0, 1), (1, 0)):
            for first_state, hi in children[first_index].first_maximum:
                for second_state, lo in children[second_index].second_minimum:
                    if hi >= lo:
                        states = (first_state, second_state) if first_index == 0 else (second_state, first_state)
                        bad.add(transition(symbol, 0, states))
    return Summary(transition(symbol, 0, unmarked), frozenset(first.items()), frozenset(second.items()), frozenset(bad))
