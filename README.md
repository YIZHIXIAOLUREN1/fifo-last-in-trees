# FIFO breadth-first orders with a prescribed last-in tree

A research preprint, Lean proofs of the combinatorial core, and a Python reference implementation. Given a finite labeled simple connected undirected graph, a root and a spanning tree, the algorithms recognize, construct and count ordinary FIFO orders in which every nonroot vertex has its specified parent as its **last previously visited neighbor**.

[Read the paper (PDF)](paper/fifo-last-in.pdf) · [Editable paper](paper/fifo-last-in.typ) · [Formal coverage](FORMALIZATION.md) · [Adversarial review](REVIEW.md) · [Verification record](verification.json)

## Results

For treewidth $k$, recognition and construction admit $f(k)(n+m)$ time on a word RAM. The Python witness builder uses binary lifting with logarithmic projection overhead. Appendix A proves that a permutation passes the computed sibling constraints and the incoming-parent check exactly when the reconstructed graph queue realizes the fixed decoration and prescribed last parents. Lean checks the reconstruction from the permutation through the complete queue word. Exact counting is in XP in treewidth and cannot be FPT unless FPT = W[1]. The reduction already works on bipartite instances of prescribed tree height two.

The paper also treats input precedence constraints at the width of the comparison-augmented graph, exact visit-position distributions, earliest/latest positions, enumeration with FPT delay, deterministic unranking and exact uniform sampling at fixed width. Position support can have gaps on five vertices. An adaptive exact counter and an independent layer-queue oracle both give **181,440** orders for the documented 44-vertex diamond.

## Try the code

Use Python 3.10 or newer from the repository root. The solver and the algorithmic tests use only the standard library.

```python
import sys
sys.path.insert(0, "src")
from fifo_queries import constrained_count, constrained_order, position_profile, unrank_order
from fifo_hybrid import adaptive_count

parents = (-1, 0, 0, 0, 3)
edges = [(a, b) for a in (0, 4) for b in (1, 2, 3)]
assert adaptive_count(parents, edges) == 2
assert position_profile(parents, edges, 1) == [0, 1, 1, 0, 0]
# The comparison between 2 and 1 raises the augmented width to three.
query = dict(before=[(2, 1)], elimination=(3, 1, 2, 0, 4))
assert constrained_count(parents, edges, **query) == 1
assert constrained_order(parents, edges, **query) == [0, 2, 1, 3, 4]
assert {tuple(unrank_order(parents, edges, i)) for i in range(2)} == {
    (0, 1, 2, 3, 4), (0, 2, 1, 3, 4)}
```

Vertices are labeled from zero. Exactly one parent is `-1`, designating the root. Positions and indices are zero-based. Without an elimination order, the original graph plus unresolved comparison edges must have width at most two. For other graphs pass an elimination permutation via `elimination=`; its induced width governs the cost. Unranking uses a fixed decomposition and decoration order, so two elimination permutations can give different indices to the same traversal. Empty families have count zero, an all-zero profile and no witness. `position_bounds` and `sample_order` return `None` on an empty family.

```sh
python -B src/audit_fifo_queries.py
python -B src/audit_fifo_adversarial.py
python -B src/audit_fifo_diamonds.py
python -B lean/audit_fifo_lean.py /path/to/lean-4.8.0/bin/lean
```

The paper is written in Typst. To rebuild using the Python binding:

```sh
uv run --isolated --with typst==0.15.2 python -c "import typst; typst.compile('paper/fifo-last-in.typ', output='paper/fifo-last-in.pdf')"
```

To run the Python example above and all four audit programs on a clean archive of the checked-out commit, rebuild the paper byte for byte and save the hashes and outputs, run this command from the repository root. It requires Git, Python, uv and Lean 4.8.0.

```sh
python tools/check_release.py . /path/to/lean-4.8.0/bin/lean my-verification.json
```

## Status and provenance

This is an AI-assisted research preprint. OpenAI Codex agents developed arguments, wrote Lean and Python code, and conducted adversarial checks under the project initiator's direction. The public version records what was checked and the limits of those checks. It has not received independent human or venue peer review. For citation and comparisons use the tagged revision of this repository.
