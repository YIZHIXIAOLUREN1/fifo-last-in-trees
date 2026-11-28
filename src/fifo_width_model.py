"""Nice-bag FIFO decorations and the finite automaton for one sibling arc."""

from collections import defaultdict
from math import factorial

from fifo_primitives import _graph, _layers
from fifo_width_term import width_two_term


# Low two bits give the branch color: neutral, descendants of s, descendants of t.
# Remaining flags accumulate incidence evidence before the vertex is forgotten.
ORIGIN = 4
S_CHILD = 8
T_CHILD = 16
FIRST_S = 32
PREVIOUS_T = 64
LAST_T = 128
RIVAL_S = 256
SIBLINGS = 1
HIT = 2


class _Node:
    def __init__(self, step, child_bags, parents, depth, prior, root):
        self.step = step
        self.root = root
        self.options = (False,)
        self.index = None
        if step.op == "introduce":
            self.index = step.bag.index(step.item)
        elif step.op == "forget":
            self.index = child_bags[0].index(step.item)
        elif step.op == "edge":
            u, v = step.item
            if depth[u] > depth[v]:
                u, v = v, u
            self.horizontal = depth[u] == depth[v]
            if self.horizontal:
                # bit=False means u -> v. Every head must accept a same-layer
                # incoming edge and the prescribed parent cannot point backwards.
                directions = ((False, u, v), (True, v, u))
                self.options = tuple(reverse for reverse, tail, head in directions
                                     if depth[parents[head]] == depth[head] and parents[tail] != head)
            elif len(prior[v]) == 1:
                self.options = (True,)
            elif parents[v] == u:
                self.options = (False,)
            else:
                self.options = (False, True)
            self.indices = (step.bag.index(u), step.bag.index(v))
            self.vertices = (u, v)
            self.parents = parents
            self.depth = depth

    def records(self, symbol, marker, children):
        op = self.step.op
        if op == "leaf":
            yield (), 0
        elif op == "introduce":
            i = self.index
            colors = (0,) if self.step.item == self.root else (0, 1, 2)
            for row, done in children[0]:
                for color in colors:
                    yield row[:i] + (color,) + row[i:], done
        elif op == "forget":
            i = self.index
            for row, done in children[0]:
                flags = row[i]
                required_marker = (flags & 3) if flags & ORIGIN else 0
                if marker != required_marker:
                    continue
                if flags & S_CHILD and flags & T_CHILD:
                    done |= SIBLINGS
                if (flags & FIRST_S and flags & PREVIOUS_T) or (flags & LAST_T and flags & RIVAL_S):
                    done |= HIT
                yield row[:i] + row[i + 1:], done
        elif op == "join":
            # Boundary colors are guessed in both child fragments.
            by_color = defaultdict(list)
            for row, done in children[1]:
                by_color[tuple(x & 3 for x in row)].append((row, done))
            for row, done in children[0]:
                for other, other_done in by_color.get(tuple(x & 3 for x in row), ()):
                    yield tuple(x | y for x, y in zip(row, other)), done | other_done
        else:
            i, j = self.indices
            u, v = self.vertices
            if self.horizontal and symbol:
                i, j = j, i
                u, v = v, u
            for row, done in children[0]:
                a, b = row[i] & 3, row[j] & 3
                updated = list(row)
                if self.horizontal:
                    if a == 1 and b == 2:
                        done |= HIT
                else:
                    if a == 2:
                        updated[j] |= PREVIOUS_T
                    if symbol:
                        if a != b:
                            if a != 0:
                                continue
                            updated[j] |= ORIGIN
                            updated[i] |= S_CHILD if b == 1 else T_CHILD
                        if a == 1:
                            updated[j] |= FIRST_S
                if self.parents[v] == u and a == 2:
                    updated[j] |= LAST_T
                if a == 1 and self.depth[u] == self.depth[self.parents[v]]:
                    updated[j] |= RIVAL_S
                yield tuple(updated), done

    def counters(self, symbol, children):
        """Return new per-slot counters and weight; bit zero records a D parent."""
        op = self.step.op
        if op == "leaf":
            return (), 1
        if op == "join":
            left, right = children
            if any(a & b & 1 for a, b in zip(left, right)):
                return None
            return tuple(a + b for a, b in zip(left, right)), 1
        row = children[0]
        i = self.index
        if op == "introduce":
            return row[:i] + (0,) + row[i:], 1
        if op == "forget":
            if (row[i] & 1) != (self.step.item != self.root):
                return None
            return row[:i] + row[i + 1:], factorial(row[i] // 2)
        if self.horizontal or not symbol:
            return row, 1
        p, v = self.indices
        if row[v] & 1:
            return None
        updated = list(row)
        updated[p] += 2
        updated[v] += 1
        return tuple(updated), 1


def _compile(parents, edges):
    root, neighbors = _graph(parents, edges)
    n = len(parents)
    graph_edges = [(u, v) for u, row in enumerate(neighbors) for v in row if u < v]
    steps = width_two_term(n, graph_edges)
    depth, _, prior = _layers(root, neighbors)
    if any(p >= 0 and depth[p] > depth[v] for v, p in enumerate(parents)):
        return root, ()
    nodes = [_Node(step, [steps[i].bag for i in step.children], parents, depth, prior, root)
             for step in steps]
    return root, nodes if all(node.options for node in nodes) else ()
