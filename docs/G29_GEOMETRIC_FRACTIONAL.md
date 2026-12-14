# An independent exact check of the published G29 dual

This release provides an independent verifier for the **existing** G29
geometric fractional-coloring certificate of Dúcz and Varga,
*A unit-distance graph in the plane with independence ratio below 1/4*,
arXiv:2606.28157v1, §4. The graph and rational dual are their
work. The contribution here is a small verifier that reconstructs the
coordinates from the papers and checks the finite certificate without an
LP solver, serialized symbolic objects, or cached graph calculations.

The accepted finite conclusion is

\[
\chi_{\mathrm{gf}}(G_{29})\ge
\frac{4000716307}{1000000018}>4.0007.
\]

This is a geometric fractional bound, rather than a claim about the ordinary
fractional chromatic number of this same graph. It gives no new bound on the
ordinary chromatic number of the plane, no six-color obstruction, and no
optimality or priority claim.

The separate [effective-box note](G29_EFFECTIVE_BOX.md) derives a finite,
non-enumerated integer-box construction from the same public G29 coordinates,
ordered congruences, and dual weights. It records a directly reproducible
parameter calculation and an ordinary averaging argument; it does not add
new input data, a Lean theorem, or a claim about the ordinary fractional
chromatic number.

## Reproduce from this repository

Python 3.12 or newer and NumPy are required. The checked environment uses
NumPy 2.5.4; the dependency is pinned separately from the other verifiers.

```bash
python3 -m venv .venv-g29
.venv-g29/bin/python -m pip install -r requirements-g29.txt
.venv-g29/bin/python -B tools/verify_g29.py
```

The command reads only the two files under `data/g29/`. It makes no network
requests and writes no artifacts. Run without Python's `-O` option. A local
run takes about eight seconds; timing is diagnostic, not part of the proof.
The final JSON reports 29 vertices, 406 pairs, 51 unit edges, 16,859 given
congruences, 498,168 independent atoms, and minimum integer slack zero.

## Coordinates and exact geometry

Write
`w1=(1+i sqrt(3))/2`, `w3=(5+i sqrt(11))/6`, and
`eta=i sqrt((415+79 sqrt(33))/8)`, using the positive square roots.
The first two coordinates are the points p and q of Dúcz–Varga §4;
the remaining 27 are the table in Matolcsi–Ruzsa–Varga–Zsámboki,
arXiv:2311.10069v4, Definition 2. The verifier transcribes these formulas
directly: index 0 is p, index 1 is q, and index j+1 is the paper's v_j.

Arithmetic takes place in the rational quotient algebra with relations
`a²=3`, `b²=11`, `c²=5`, `t²=(415+79ab)/8`, `i²=-1`.
Zero reductions prove identities in the specified complex embedding;
no assertion that the displayed monomials form a field basis is needed.
Every required nonzero test is separately certified by outward rational
square-root bounds with denominator `2^128`. All 406 pairs are checked:
the 29 points are distinct, exactly 51 pairs are at distance one, and every
other pair is separated from distance one.

Each supplied congruence lists two equally sized independent subconfigurations
with an ordered correspondence. The verifier checks their full squared
distance matrices. Equality ensures a Euclidean congruence, including
reflections. The 16,859 rows are a valid subset of possible congruences;
the verifier does not claim that they exhaust all congruences.

## What the dual proves

Let I run through all independent subsets of G29, including the empty set.
Associate a nonnegative atom weight x_I, put `e_I=1[0 in I]`, and for each
given row r=(S,S') put `C_(r,I)=1[S subset I]-1[S' subset I]`.
The finite relaxation minimizes `sum_I x_I`, subject to
`sum_I e_I x_I=1` and `sum_I C_(r,I) x_I=0`.
The first 28 rows equate all singleton marginals with that of vertex 0.
These are necessary constraints of the geometric fractional-coloring LP;
using only some valid congruences gives a relaxation, so a dual lower bound
for it also bounds the full geometric LP.

The script enumerates every independent subset once by successively omitting
or adding each vertex. With `N=4000716307`, `D=1000000018`, and the supplied
integer-scaled multipliers y_r, it checks, for every atom,

```text
D - N e_I + sum_r y_r C_(r,I) >= 0.
```

Multiply by x_I and sum. The equality constraints cancel the congruence
terms, giving `D sum_I x_I >= N`, which proves the stated bound.
The checked absolute bound on every intermediate integer accumulation is
`6000651613190 < 2^63`; NumPy int64 arithmetic therefore does not overflow.
All 498,168 inequalities pass, with exactly one zero-slack atom.

## Input provenance and evidence level

`congruences.txt` and `rational_dual.txt` are unchanged text inputs from the
authors' `snail.zip` attachment, linked from their Rényi Institute page.
Their SHA256 values are respectively
`f6374e5f79cd4565c36c613656d3b75410c9258a010bf859a1c7cff526f87110`
and `c30e2b3d3e7b50c01fe3bcdc17df80cf7053f0e73a756ec9965088c8dd50c106`.
The coordinate serialization in that attachment is unnecessary here.
Bibliographic and attachment links are in [References](REFERENCES.md).

This is exact finite Python/NumPy verification and an ordinary mathematical
dual argument. It is not a Lean kernel proof. The effective-box construction
is checked only at the parameter level: the huge point set and its edge set
are not enumerated. External amplification theorems, density claims, and
claims about the ordinary fractional chromatic number remain outside this
release. The standard-real and Euclidean-distance bridges for the separate
Lean interval theorem remain open.
