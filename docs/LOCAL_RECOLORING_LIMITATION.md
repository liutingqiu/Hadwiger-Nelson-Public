# A local limit on recoloring arguments

This note records two limited results for locally finite Jordan maps whose edges
are finite line segments or unit-circle arcs. It does not construct a coloring
of the plane or imply a new bound on the Hadwiger–Nelson chromatic number.

## A four-disk witness

Let

\[
 a=5/13,\qquad b=12/13,\qquad \varepsilon=1/100,
 \quad u=(0,0),\quad w=(2a,0),\quad p_s=(a,sb)\ (s\in\{-1,1\}).
\]

Take the union of the four open disks of radius \(\varepsilon\) centered at
\(u,w,p_+,p_-\). The points \(p_s\) are the two transverse intersections of
the unit circles about \(u\) and \(w\). This domain carries a proper
point-coloring with six colors and a locally finite map made from three
incident edges at each of \(u,w\). The coloring exhibits a real two-color
switch along each unit circle at each \(p_s\), even though the two changing
colors have no common edge in the disk around that intersection.

Here is the coloring rule. At either center, use reflected local coordinates
\((X,Y)\), with its three incident open sectors colored \(+\), \(0\), and
\(-\). At \(u\) assign these colors \(1,2,3\), and at \(w\) assign
\(4,5,6\). The three edges are the positive horizontal ray and the two short
unit-circle arcs

\[
 \gamma_s(\delta)=\frac{\delta^2}{2}(a,sb)
 +\delta\sqrt{1-\delta^2/4}(-b,sa),\qquad 0<\delta<\varepsilon.
\]

The rest of each center disk is divided by these arcs and the ray into its
three sectors. In a disk about \(p_s\), write \(h=z-p_s\), and choose
\(v\in\{u,w\}\) that maximizes \(|(p_s-v)\cdot h|\), breaking ties in favor
of \(u\). If the selected dot product is negative, give \(z\) the side color
\(s\) from center \(v\); if positive, give it the middle color from \(v\).
At \(h=0\), use the side color \(s\) from \(w\). On the four sector rays,
assign the adjacent face color specified by the same rule. These assignments
make \(p_s\) a four-valent point with four incident face colors.

The rule is proper for every pair of points in the four-disk domain. Within a
disk, its diameter is \(1/50<1\). The center separation is \(10/13\), so the
two center disks are wholly at distance less than one; the two intersection
disks are separated by \(24/13\), so all their cross-distances exceed one.
For each of the other four disk pairs, the centers are exactly one unit apart.
The rational verifier checks that the assigned sign dominates the possible
bilinear error by

\[
2\min(a,b)-\varepsilon=987/1300>2\varepsilon=1/50,
\]
which excludes unit-distance pairs with the same color. It also checks the
sector incidences and confirms the two colors seen on either side of the unit
circle at \(p_s\) have no shared boundary edge in that disk.

Thus, a local true color switch and a two-color pseudo-color do not by
themselves produce a traceable edge of those colors. This is a finite local
counterexample to that inference; it is not a counterexample to a full-plane
recoloring theorem.

## A conditional endpoint-distance lemma

Suppose points \(x,x'\) have distance greater than one, and a common color
can be followed from each point to endpoints \(y,y'\) through the closures
of the same connected open faces \(U,V\), respectively. Properness makes
\(|p-q|-1\) nonzero on the connected set \(U\times V\), so it has constant
sign there. Taking limits at \(x,x'\) fixes that sign as positive; limits at
\(y,y'\) give \(|y-y'|\geq1\).

If \(y,y'\) are locally finite map vertices with the same three adjacent
open-face colors, the equality case is impossible: at each vertex, the unit
circle centered at the other vertex has open-face points on both sides. Among
three shared colors, at least one side has a single color. The common-face
distance sign forces that color onto the same side at both vertices, while
points approaching the two unit circles from those sides can be chosen with
distance strictly below one (outer side) or strictly above one (inner side),
contradicting properness. Hence \(|y-y'|>1\) under these additional vertex
hypotheses.

The lemma requires the stated same-face tracking. Geometric connection along
an edge alone does not supply it. Neither result closes the remaining global
candidate-avoidance argument.

## Reproduce

This exact rational check uses only Python's standard library and files in
this repository:

```bash
python3 -B tools/verify_local_recoloring.py
```

The check verifies rational inequalities, local sector incidences, properness
between the four disks, and the two-color switch. The endpoint-distance lemma
is an ordinary mathematical argument, not a Lean theorem. No full-plane
coloring or chromatic bound follows.
