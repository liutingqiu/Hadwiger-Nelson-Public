# Exact geometry of a 69-label phase family

This result classifies **every unit-distance and coincidence condition** in one
specified family of 69 labeled points, throughout its positive-root domain.
There are 2,346 unordered label pairs, 24 exceptional phases and 25 intervening
open intervals. Every ordinary interval has 69 distinct points and exactly the
same 201 unit-distance label pairs. Extra edges and, at some exceptional phases,
coincident labels occur at the explicitly isolated algebraic parameters.

This is an exact computational geometry result. It supplies no common coloring
across phases, no Borel coloring, no trace or extension to the plane, and no new
bound for the chromatic number of the plane. It adds no Lean theorem and does
not change the custom `ArchOrderedField` scope of the existing interval theorem.

## Reproduce from the public files

The existing endpoint and finite-graph verifiers use the Python standard
library. This additional algebraic check uses the pinned SymPy dependency:

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-phase.txt
.venv/bin/python -B tools/verify_phase_family.py all
```

Python 3.11 or newer is recommended. No solver, GPU, discovery run or private
Git object is required. The command reads only the public data and the three
public geometry/checker modules. It reconstructs the coordinates and all pair
equations, checks all factor products, isolates all roots by exact Sturm
counts, substitutes them into the original positive-root equations, and
reconstructs the phase graphs. All arithmetic used to certify roots and signs
is rational; displayed decimals in the data are only labels for readers.

The command also rejects eight specific negative controls: missing and
duplicated pairs, a corrupted edge equation, the wrong square-root sign, the
wrong embedding of $\sqrt3$, a claimed extra edge at the ordinary phase $t=0$,
missing exceptional edges, and inclusion of an excluded domain endpoint.
These controls supplement the full check; they do not establish it by
themselves. For shorter individual runs, the stages are `geometry`, `roots`,
`equations`, `tables` and `evidence`; `all` runs all five.

## Coordinates and domain

Work in the complex plane with

$$
s=\sqrt3>0,\qquad \zeta=\frac{1+is}{2},\qquad
\rho=\frac{s+i}{2},\qquad (c_0,c_1,c_2)=(0,1,\zeta),\qquad
d_j=\rho\zeta^j.
$$

Indices $i$ range over $0,1,2$ and $j$ over $0,\ldots,5$, cyclically. Set
$u=x+iy$, where $x^2+y^2=1$ and $x>0$, and define

$$
\begin{aligned}
X_i&=c_i,\\
A_{i,j}&=c_i+u d_j,\\
B_{i,j}&=c_i+u(d_j+d_{j+1}),\\
D_{i,j}&=\sum_{k\ne i}c_k-c_i+u d_j.
\end{aligned}
$$

The six ordered endpoint pairs $(i,j,k,l)$ are

```text
(0,0,1,2), (0,0,2,4), (0,1,2,3),
(0,5,1,3), (1,1,2,5), (1,2,2,4).
```

For each, write $p=A_{i,j}$, $q=A_{k,l}$ and take two additional labels

$$
U_{i,j,k,l,\sigma}=\frac{p+q}{2}-\sigma a i(q-p),\qquad
\sigma\in\{-1,1\},\qquad
a=\sqrt{\frac{s x}{4(2-sx)}}>0.
$$

Thus there are $3+18+18+18+12=69$ labels. The endpoint difference has squared
length $4-2sx$, strictly between 0 and 4 on this domain, and these two $U$
points are its two distinct common unit neighbors. The signs are fixed by
these formulas, including through exceptional phases.

Use the bijective half-angle parameter

$$
-1<t<1,\quad h=1+t^2,\quad
x=\frac{1-t^2}{h},\quad y=\frac{2t}{h},\quad
\kappa=(2-s)+(2+s)t^2,\quad r=s(1-t^2),\quad
a=\sqrt{\frac{r}{4\kappa}}.
$$

The inverse is $t=y/(1+x)$. Both signs of $y$ and $t=0$ are included.
Here $h>0$, $\kappa>0$, $r>0$ and $2-sx=\kappa/h>0$.
The endpoints $t=\pm1$ have $x=a=0$ and are excluded. Their one-sided
limits are recorded separately and never used as points of the open domain.

## What the certificate checks

Every coordinate can be written

$$
p_v=\frac{P_v(t)+aQ_v(t)}{4h},\qquad
P_v,Q_v\in\mathbb Q(s)[t]^2.
$$

For a pair, let $\Delta P=P_v-P_w$, $\Delta Q=Q_v-Q_w$ and
$C=|\Delta P|^2$, $L=2\Delta P\cdot\Delta Q$, $M=|\Delta Q|^2$.
For $\delta=1$ (unit distance) and $\delta=0$ (coincidence), form

$$
F_\delta=4\kappa(C-16h^2\delta)+rM,\qquad G=4\kappa L.
$$

The exact distance identity is

$$
|p_v-p_w|^2-\delta=
\frac{F_\delta+aG}{64\kappa h^2}.
$$

The denominator is strictly positive. Equations are merged only after
division by a nonzero constant in $\mathbb Q(s)$, whose inverse is checked.
This leaves 355 equations $F+aG=0$ for all 4,692 pair/condition combinations.

For $G=0$, candidate roots come from the rational norm of $F$. Otherwise
they come from the rational norm of $E=4\kappa F^2-rG^2$. The checker
verifies the full products of all 120 rational irreducible factors, including
multiplicities, and uses exact Sturm sequences to count every root in
$(-1,1)$. Disjoint rational isolating intervals identify 24 candidates.

Squaring and conjugation can introduce false roots. At each candidate,
the check returns to the positive $s$ embedding. For $G\ne0$, it requires
$E=0$ and either $F=G=0$ or $FG<0$; for $G=0$, it requires $F=0$.
Of 286 equation/candidate combinations, 154 satisfy the original equation,
34 are rejected for the wrong $s$ embedding and 98 for the wrong $a$ sign.
Every candidate phase has at least one actual unit or coincidence event.

| Classification on the complete open domain | Unit-distance pairs | Coincident pairs |
|---|---:|---:|
| Identically zero | 201 | 0 |
| Constant nonzero | 225 | 426 |
| Variable but nowhere zero | 930 | 1,671 |
| Has finitely many zeros | 990 | 249 |
| Total | 2,346 | 2,346 |

The graph on each open interval follows from this complete root exclusion,
along with continuity. The saved rational representative of each interval is
an additional check, rather than the argument for coverage of the interval.

At every exceptional phase the checker takes the full equivalence closure of
the coincident labels and deduplicates the unit edges. For example, at
$t=\pm(2-\sqrt3)$, corresponding to phase $\phi=\pm\pi/6$, the 69 labels
represent only 21 distinct points. The 705 unit label pairs yield 45 geometric
edges, and 114 label pairs coincide. Those label counts must not be reported
as the size of a graph with 69 distinct vertices. At each excluded endpoint
limit there are also 21 points and 45 edges, with different label-pair counts.

## A direct exact extra-edge example

The smallest positive exceptional parameter has a simple expression:

$$
\tau=\frac{4-\sqrt{15}}{7+4\sqrt3},\qquad 0<\tau<\frac1{100}.
$$

At this phase, three pairs that are nonedges at $t=0$ become unit edges:

| Pair ID | First label | Second label |
|---:|---|---|
| 1889 | $D_{0,2}$ | $D_{1,5}$ |
| 1919 | $D_{0,3}$ | $D_{2,0}$ |
| 2095 | $D_{1,4}$ | $D_{2,1}$ |

For each pair, direct calculation gives squared distance minus one equal to
$7-4\sqrt3 x-4y$. After substituting the half-angle coordinates, its zero
condition is

$$
(7+4\sqrt3)t^2-8t+(7-4\sqrt3)=0,
$$

which is satisfied by $\tau$. At $t=0$ the distance difference is
$7-4\sqrt3>0$. The certificate identifies this radical with root `r012`
using exact rational square-root bounds and its isolating interval. Its
rational minimal polynomial is
$t^4-112t^3+258t^2-112t+1$.
This establishes an isolated extra edge without auxiliary $U$ square roots.
It also explains why a finite phase scan can miss actual exceptional edges.

## Files and trust boundary

All data are under [data/phase_family](../data/phase_family):

| File | Contents |
|---|---|
| `geometry.json` | Label order, coordinates, six endpoint pairs, all 2,346 pair-to-equation maps and exact scales |
| `equations.json` | The 355 $F,G$ polynomial pairs |
| `factor-catalog.json`, `equation-factors.json` | Rational factors, multiplicities and exact root counts |
| `root-catalog.json`, `equation-classification.json` | Isolating intervals and all original-branch substitutions |
| `classification.json` | Both classifications for every label pair |
| `phase-table.json`, `phase-graphs.json` | All exact exceptional phases, quotient graphs, open intervals and excluded endpoint limits |
| `counterexamples.json` | The radical example and false-root controls |

Polynomial arrays are stored from low degree to high degree, with each
coefficient `[q,r]` denoting $q+r\sqrt3$, except the rational minimal-polynomial
coefficient arrays, which are stored high degree first. Labels are sorted in
Python tuple order (`A`, `B`, `D`, `U`, `X`); pair IDs enumerate
`combinations(range(69), 2)`. Quotient graph vertex IDs enumerate all
coincidence classes, sorted by their original label IDs.

[The checker](../tools/verify_phase_family.py) uses its own
`fractions.Fraction` quadratic-field and polynomial arithmetic for distances,
factor products, Sturm counts and signs. SymPy checks rational irreducibility
and the identities connecting [the symbolic branches](../tools/phase_geometry.py)
to both the stored coordinates and [the fixed-phase algebraic coordinates](../tools/phase_fixed_geometry.py).
The public verifier does not import any generating or root-discovery program.
The remaining trust includes Python, SymPy and the explicitly stated
coordinate specification; this is not a Lean kernel proof.

The classification quantifies over all phases of this fixed family. It does
not check unit edges between points belonging to different phases. Separate
colorings at separate phases would have quantifiers $\forall u\,\exists C_u$;
a common coloring requires $\exists C\,\forall u$, together with all
cross-phase unit edges and equality constraints. Neither assertion about
coloring follows from the geometry tables alone.
