# A four-chromatic graph in an open annulus

Published 2026-12-07. This is an exact finite-graph certificate, checked by
Python with integer and rational arithmetic. It is separate from the Lean
off-diagonal interval theorem.

## Result

Let

\[
 c=(-1/16,-1/8),\qquad
 A=\{x\in\mathbb R^2:597/1000<\lVert x-c\rVert<1403/1000\}.
\]

The supplied selection of **714 distinct points** lies inside this open
annulus. All 254,541 unordered pairs have been checked exactly, giving
**1,779 unit-distance edges**. The induced graph has chromatic number
**exactly four**:

- the stored four-color assignment is proper on every edge;
- the three-color CNF has 2,142 variables and 6,051 clauses, with no fixed
  vertex colors or other extra restrictions;
- its LRAT certificate passes the independent positive-hint RUP verifier.

Consequently, the entire annulus cannot be colored with three colors. The
four-color assignment colors the finite graph; it does not supply a
four-coloring of the whole annulus. This result gives no new bound for the
ordinary Hadwiger–Nelson problem and makes no optimal-width or priority claim.

## Public inputs and reproduction

Run from the repository root:

```bash
python3 -B tools/verify_annulus.py
python3 -B -m unittest discover -s tests -v
```

No SAT solver or third-party Python package is needed. The verifier uses:

| Public file | Role |
|---|---|
| `data/finite/graph_1614.json` | Existing exact coordinates and source edge list |
| `data/finite/annulus_714.json` | Vertex indices, center, half-width and disk radius |
| `data/finite/annulus_714_k4_witness.json` | Four-color assignment in the selected vertex order |
| `data/finite/annulus_714_k3.cnf.gz` | Unrestricted three-color graph encoding |
| `data/finite/annulus_714_k3.lrat.gz` | Three-color UNSAT certificate |
| `tools/verify_annulus.py` | Independent geometry, encoding and proof checks |

The points are a subset of the already published 1,614-vertex graph. They are
not a new larger chromatic lower bound. Coordinates use the same
multiquadratic basis. The checker compares squared distances to one by exact
integer arithmetic, without a floating-point tolerance, and reconstructs the
complete unit-edge set among the selected points. It also checks the actual
CNF against that edge set before verifying the proof. The CNF asks for at
least one color per vertex and forbids equal colors across edges; choosing
one true color at each vertex would give a proper three-coloring.

The new checks are finite Python certificate checks, not a Lean kernel proof
of the graph. The interval theorem's custom `ArchOrderedField` scope remains
as described in [STATUS.md](STATUS.md).

## A quantitative consequence for Borel proper colorings

The checker additionally verifies that the 714 open disks of radius
\(\sigma=1/2500\), one about each vertex, are pairwise disjoint and contained
in \(A\). Positive square roots in the coordinate field are enclosed by
rational outward bounds. The strict radius inequalities and disk separation
checks therefore use no numerical tolerance.

Here is an ordinary mathematical consequence, distinct from the finite
certificate check. Suppose a Borel proper coloring of the whole plane with
finitely many colors is given. For any specified set \(T\) of three colors,
and any translate \(A'\) of \(A\),

\[
 \lambda\{x\in A': f(x)\notin T\}\ \ge\ \pi/2500^2.
\]

To see this, translate the finite graph so its annulus is \(A'\). For every
common displacement \(h\in B(0,\sigma)\), at least one of its translated
vertices has a color outside \(T\), because the graph is not three-colorable.
Integrating the sum of these 714 indicators over \(h\) gives at least
\(\pi\sigma^2\). The corresponding vertex disks are disjoint and lie in
\(A'\), so their total area of colors outside \(T\) is bounded above by the
area of those colors in \(A'\). This proves the inequality. Measurability is
used for these integrals. This statement is made for proper Borel colorings;
no weak-to-proper coloring transfer is asserted here.

## 中文说明

这次公开的是一个可以独立复核的**局部四色障碍**：在圆心为
\((-1/16,-1/8)\)、内外半径分别为 \(0.597\) 和 \(1.403\) 的圆环里，
挑出 714 个点，只连接相距恰好一个单位的点。已经逐对精确核对距离，
并同时提供“四色确实够用”的方案和“三色肯定不够”的可重放证书。

因此，这个圆环不能只用三色涂好。这里证明恰好需要四色的是这张有限图，
尚未给出整个圆环的四色方案，也没有解决全平面究竟需要几色的问题。
对有面积可测意义的正常全平面着色，还能推出：在这样的任意圆环中，
任意指定三种颜色以外的颜色至少要占据 \(\pi/2500^2\) 的面积。
