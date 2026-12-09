# Complementary three-color groups in maps with unit circular arcs

**2026-12-09**

Assume a pointwise proper six-coloring for unit distance, given by a locally
finite Jordan map in the plane. The open faces are connected and monochromatic,
adjacent faces across an edge have different colors, and each point on an edge
or at a vertex has one actual color drawn from the open faces whose closures
contain it. Every edge is a finite concatenation of line segments or unit
circular arcs. At a vertex incident to exactly three open-face colors, assume
the degree is three. These hypotheses allow vertices with four or more
open-face colors.

Let $u$ and $w$ be two such three-color vertices whose open-face color sets
are complementary, and suppose $0<|u-w|<2$. **Both intersections of their unit
circles must be incident to at least four distinct open-face colors.** For a
fixed $u$, there are at most three candidate locations for such a $w$. In
particular, if every point is incident to at most three open-face colors, no
such pair exists.

This extends the close complementary-center exclusion in Corollary 3 to the
stated arc maps under the extra three-color incidence bound. The radial
argument starts from §6, Propositions 9–11. Theorem 1 assumes finite
intersection between each boundary and every unit circle. Theorem 2 addresses
polygonal maps. Question 2 asks about locally finite maps without the
forbidden-arc and three-color degree restrictions. [Sokolov and Voronov, v1](https://arxiv.org/abs/2502.01958v1)

## Where a radial band can vanish

Translate $u$ to the origin and call its set of three colors $M$. Each
first edge piece from $u$ has exactly one point $x_i(\delta)$ at distance
$\delta$ from $u$ for $0<\delta<\delta_0<1$, with $\delta_0$ chosen small
enough for all three pieces. Distance from $u$ increases initially on each
straight segment or unit arc. The three edges separate the three distinct
pairs of colors from $M$.

On the ray in unit direction $e$, the positive solution of
$|re-x_i|=1$ is
$\rho_i=e\cdot x_i+\sqrt{1-\delta^2+(e\cdot x_i)^2}$. The other root is
negative. Write $h_\delta(e)$ for the median of these three positive roots.
When $1<r<h_\delta$, the point $re$ is farther than one from $u$ and closer
than one to at least two $x_i$. When $h_\delta<r<1$, both inequalities
reverse. For each color in $M$, one of those two edges and $u$ have a
common open face of that color. In that face we can choose interior points
arbitrarily close to the corresponding $x_i$ and to $u$. The distances
from $re$ to those interior points straddle one, so connectedness supplies
a unit neighbor in the face. This excludes all of $M$. The strict
inequalities also hold in an open neighborhood of $re$, regardless of
the actual boundary color assigned there.

The band is open at both ends. At $r=1$ the center itself excludes its
actual color. At $r=h_\delta$ at least one edge comparison is an equality,
so the strict-band argument alone gives no endpoint rule. The band is
empty when $h_\delta=1$.

Call a fixed direction $e$ **bad** if $h_\delta(e)=1$ for every
$0<\delta<\delta_0$, and write $F_u$ for this set. Equivalently the median
of the three thresholds
$L_i(e,\delta)=2e\cdot x_i(\delta)-\delta^2$ is zero throughout that
interval. The index attaining zero may vary with $\delta$. For every such
$\delta$ at least one $x_i(\delta)$ belongs to the unit circle centered at
$u+e$. A straight first piece or a first arc on a different circle
contributes at most one intersection other than $u$. Thus some first arc
must share that circle. Thus $F_u$ is contained in the set of center
directions of the first arcs, of which there are at most three. For a first arc centered at $u+n$ with unit initial tangent $t$,
$x_i(\delta)=\tfrac{\delta^2}{2}n+\delta\sqrt{1-\delta^2/4}\,t$ in coordinates
relative to $u$. The threshold then has coefficients $2e\cdot t$ and
$e\cdot n-1$ on $\delta\sqrt{1-\delta^2/4}$ and $\delta^2$, respectively.
When one threshold is identically zero, the median stays zero exactly when
the other two thresholds weakly straddle zero at every $\delta$.

A direction outside $F_u$ has a fixed $\delta$ giving a strict band on one
side. By continuity, any compact subarc of that strict-sign set has a
uniform positive band thickness on that side. If $F_u$ is empty, these
angular neighborhoods give a finite cover, as in Corollary 2 with the
radial interval open at $r=1$. On overlaps with bands on both sides, all
open faces whose closures meet the intervening circle locally have colors
outside $M$. This follows because an open face approaching the circle
there meets at least one of the bands. The actual circle points there also
have colors outside $M$.

With $F_u$ empty, choose a smooth partition of unity $\phi_j$ subordinate
to a finite cover by arcs with a uniform band assigned a side $s_j=\pm1$.
For sufficiently small $\varepsilon>0$, the radial graph
$r=1+\varepsilon^2\sum_j s_j\phi_j(e)$ stays inside the complementary-color
region. A nonzero displacement uses an active band of its sign. A zero
displacement has active bands on both sides. The radial deviation and
tangent angle error are both $O(\varepsilon^2)$. If there is a bad direction,
it is an isolated zero of $h_\delta-1$ for any fixed $\delta>0$, since each
equation $2e\cdot x_i(\delta)=\delta^2$ has at most two solutions on the
direction circle. If that point on the circle has an actual complementary
color, the local graph $r=(1+h_\delta(e))/2$ gives a pointwise
complementary-color crossing there. Positive thickness at the crossing
and crossings at bad points of actual color in $M$ remain open.

## Why each intersection requires four colors

Let $p$ be either intersection of the unit circles of $u$ and $w$.
They cross transversely. If the direction of $p$ at $u$ were outside $F_u$,
the circle of $w$ would enter a one-sided open complementary band of $u$
arbitrarily near $p$. Choose a point of that arc away from the finitely
many bad directions of $w$, and move a sufficiently small radial distance
into a complementary band of $w$. The point would belong to two bands
with disjoint allowed colors. Apply the argument at both intersections
and exchange the centers. Hence both intersections $p_+,p_-$ are bad at
both centers. For fixed $u$, each pair of non-antipodal points in $u+F_u$
determines a possible second center $w=p_++p_--u$. There are at most
$\binom{3}{2}=3$ pairs, and each candidate still has to satisfy the
vertex, color and bad-direction conditions for $w$.

To count actual incident colors, fix a color $a\in M$ and choose a point
$z$ in its open face at $u$ with $|z-p|\ne1$. For $q$ sufficiently close
to $p$, the sign of $|z-q|-1$ stays fixed. If $|q-u|-1$ has the opposite
sign, a point in the same face sufficiently close to $u$ has the opposite
sign to $z$. Connectedness gives a unit neighbor of $q$ in the face, so
$q$ cannot have color $a$. Each color of $M$ can therefore occur on at
most one strict side of the circle of $u$ near $p$.

Approach $p$ along the two branches of the circle of $w$ on opposite sides
of the circle of $u$. Avoid the finite bad set of $w$. In the open bands
of $w$ take points in open faces arbitrarily close to those branches and
on the same respective sides of the circle of $u$. Their colors lie in
$M$. Local finiteness and the finite arc and segment decomposition give
only finitely many open faces locally, so on each side we can take a
sequence in a single face whose closure contains $p$. The two faces
have different colors by the one-side property. Exchanging $u$ and $w$
gives two more different colors from the complement of $M$. Thus each
intersection is incident to at least four distinct open-face colors.
A bound of three incident open-face colors at either intersection would
already rule out the pair. A map of maximum degree three satisfies this
bound everywhere.

## Exact replay and scope

Run `python3 -B tools/verify_unit_arc_bands.py` with Python 3.11 or newer.
The script uses rational arithmetic to check the unit-circle intersections
for centers $(0,0)$ and $(6/5,0)$ at $p_\pm=(3/5,\pm4/5)$. At the first
center, take two arcs supported on circles centered at $p_\pm$ with initial
tangents $(-4/5,\pm3/5)$, and a line pointing along $(1,0)$. At the second
center, reflect these directions about the vertical line through the
intersections. At each center and in either intersection direction the
thresholds consist of a zero, a negative arc term and the positive line
term $\delta(6/5-\delta)$ for $0<\delta<1$. The replay checks the exact
coefficients, a rational arc chord, an antipodal sign, and strict transverse
signs at both intersections in both circle orders.
This example concerns only local geometry and carries no coloring. The
conditional claims above follow from the ordinary-mathematics argument.

For general arc maps the hypotheses allow vertices with four open-face
colors. The argument leaves open either ruling out the two
required intersections or finding a complementary pair outside the finite
candidate set in the center-selection argument. The recoloring and
pseudocolor steps of §7, including Lemma 4,
and the same-color-group argument of §6.2 still need work. This result
gives no full-plane six-coloring or new plane chromatic bound and includes
no Lean theorem.

Codex assisted the unit-arc analysis and the exact replay.
