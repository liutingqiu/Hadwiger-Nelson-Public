# An effective finite box from the published G29 dual

This note records a direct finite construction derived from the already
published G29 geometric fractional dual. The G29 coordinates, ordered
congruence inputs, and rational dual weights remain attributed to Dúcz and
Varga and are unchanged. The new calculation gives explicit finite
parameters for a large integer box; it does not claim priority or an
optimal size.

Let \(G_{29}\) be the 29-vertex unit-distance graph checked in
[the G29 verifier note](G29_GEOMETRIC_FRACTIONAL.md). The construction
described below gives a finite set \(Y\) of distinct plane points, with all
distance-one pairs taken as edges, such that

\[
 |Y|=2^{300118176},\qquad
 \frac{\alpha(Y)}{|Y|}
 \leq \frac14-\frac{537847}{10^{12}}.
\]

The box is not enumerated: there is no practical vertex list, edge list, SAT
instance, or exhaustive scan of its pairs in this release. The statement is
supported by the exact finite input checks, the displayed parameter
calculation, and the ordinary averaging and field arguments in this note.

## Reproduce

Python 3.12 or newer and NumPy are required. The existing finite certificate
check and the new parameter check use only the two public files under
`data/g29/`.

```bash
python3 -m venv .venv-g29
.venv-g29/bin/python -m pip install -r requirements-g29.txt
.venv-g29/bin/python -B tools/verify_g29.py
.venv-g29/bin/python -B tools/verify_g29_box.py
```

The new command verifies both input SHA256 values and the exact dual header
before invoking the old verifier as a library. It rejects Python optimization
mode and a nonempty `PYTHONOPTIMIZE` environment variable because the
underlying exact checks use assertions:

```bash
python3 -O tools/verify_g29_box.py
PYTHONOPTIMIZE=1 python3 tools/verify_g29_box.py
```

Both commands must exit nonzero. The command accepts the same kind of isolated
data directory through `--data-dir`, which makes tamper tests reproducible
without changing the repository.

## Public inputs and finite check

The public verifier reconstructs the 29 paper coordinates in its specified
positive-radical embedding, checks all 406 pairs and the 51 unit edges, and
checks all 16,859 supplied ordered congruence rows. It generates all 498,168
independent subsets, including the empty set, and checks the integer-scaled
dual inequality for every one. The new command reuses the returned ordered
left/right labels and integer weights; it does not read a log or duplicate the
coordinate table.

The two input hashes are

```text
data/g29/congruences.txt  f6374e5f79cd4565c36c613656d3b75410c9258a010bf859a1c7cff526f87110
data/g29/rational_dual.txt c30e2b3d3e7b50c01fe3bcdc17df80cf7053f0e73a756ec9965088c8dd50c106
```

The dual header is
`# exact_lower_bound 4000716307 1000000018`. The existing verifier checks a
dual certificate for the finite geometric fractional lower bound
\(4000716307/1000000018>4.0007\); the effective-box calculation uses this
same \(N=4000716307\) and \(D=1000000018\).

## Reconstructible parameters

Write \(a=\sqrt3\), \(b=\sqrt{11}\), \(c=\sqrt5\),
\(t=\sqrt{(415+79ab)/8}\), and let \(i^2=-1\). The 16 coefficient basis
\(\mathcal B\) is represented by masks

```text
0, 3, 4, 7, 9, 10, 13, 14, 17, 18, 21, 22, 24, 27, 28, 31
```

Bits 1, 2, 4, 8, and 16 denote \(a,b,c,t,i\), respectively. A generator in
the table is a rational linear combination of these masked monomials. For
each row, \(W_j\) is the total absolute dual weight in the group, \(d_j\) is
the common denominator used for the two multiplication matrices, \(h_j\) is
the maximum scaled row sum, \(c_j\) is the corresponding bit cost, and
\(m_j\) is the selected exponent radius.

| \(j\) | \(W_j\) | \(d_j\) | \(h_j\) | \(c_j\) | \(m_j\) | generator |
|---:|---:|---:|---:|---:|---:|:---|
| 1 | 1770761993 | 14 | 22 | 5 | 68884 | `0:-13/14 17:-3/14` |
| 2 | 355195 | 362 | 1102 | 11 | 658 | `0:-325/362 3:-3/181 17:-25/181 18:39/362` |
| 3 | 4298053 | 8 | 22 | 5 | 3394 | `0:-7/8 21:-1/8` |
| 4 | 716388 | 384 | 9678 | 14 | 828 | `0:-167/192 3:5/192 9:-1/192 10:-1/192 17:-23/192 18:-17/192 24:13/192 27:-1/192` |
| 5 | 370898 | 60 | 168 | 8 | 788 | `0:-17/20 3:-1/60 17:-17/60 18:1/20` |
| 6 | 2207419718189 | 6 | 16 | 4 | 2719153 | `0:-5/6 18:-1/6` |
| 7 | 1060085 | 134 | 506 | 9 | 1257 | `0:-52/67 3:-3/134 17:-13/134 18:12/67` |
| 8 | 169651538 | 134 | 506 | 9 | 15892 | `0:-52/67 3:3/134 17:-13/134 18:-12/67` |
| 9 | 1690949331 | 18 | 90 | 7 | 56890 | `0:-2/3 3:-1/18 17:-2/9 18:1/6` |
| 10 | 137017349 | 444 | 1632 | 11 | 12919 | `0:-91/148 3:5/444 17:-13/444 18:-35/148` |
| 11 | 858824 | 326 | 1394 | 11 | 1023 | `0:-100/163 3:9/326 17:-12/163 18:-75/326` |
| 12 | 1046089 | 148 | 800 | 10 | 1184 | `0:-77/148 3:-9/148 17:-21/148 18:33/148` |
| 13 | 1520609079 | 148 | 800 | 10 | 45137 | `0:-77/148 3:9/148 17:-21/148 18:-33/148` |
| 14 | 476797637 | 124 | 532 | 10 | 25275 | `0:-55/124 3:-3/124 17:-5/124 18:33/124` |
| 15 | 1363486097 | 124 | 532 | 10 | 42741 | `0:-55/124 3:3/124 17:-5/124 18:-33/124` |
| 16 | 964484734 | 18 | 62 | 6 | 46408 | `0:-7/18 18:-5/18` |
| 17 | 242355991646 | 12 | 72 | 7 | 681082 | `0:-1/4 3:-1/12 17:-1/12 18:1/4` |
| 18 | 4419900444 | 10 | 34 | 6 | 99347 | `0:-1/10 18:-3/10` |
| 19 | 47286 | 446 | 2300 | 12 | 230 | `0:-7/223 3:-27/446 17:-3/446 18:63/223` |

The script checks all 19 rows, \(\sum_jm_j=3823090\), and

\[
\left\lfloor 10^9\sum_j\frac{W_j}{2m_j+1}\right\rfloor
=699994480447385<10^9\cdot700000.
\]

For a reproducible choice of radii, set
\(s_j=1+\lfloor\sqrt{W_jc_j}\rfloor\) and \(S=\sum_js_j\), then use
\(m_j=\lfloor W_jS/(2\cdot700000\,s_j)\rfloor+1\).
The script deterministically selects each generator up to sixth roots and
conjugation, verifies its unit norm, and prints the table and JSON parameters.

The common base denominator and height are

```text
d0 = 30578842736930880
h0 = 362577706737894720
log2(K) = 18757362
```

Here \(K=2^{18757362}\) bounds the absolute coefficient size after the
common denominator is applied. Multiplying the coefficients of every
\(\zeta^uJ^ev\), for each G29 point and each selected isometry translation,
by \(d_0\) yields integers of height at most \(h_0\). For each \(j\),
multiplying either multiplication matrix for \(g_j\) and \(g_j^{-1}\) by
\(d_j\) yields an integral matrix with absolute row sums at most \(2^{c_j}\),
and \(d_j\leq2^{c_j}\). Padding a shorter word with \(d_j I\) gives the same
bound for all \(|n_j|\leq m_j\). Thus \(Q=d_0\prod_jd_j^{m_j}\) clears
denominators and the resulting coefficient height is at most
\(2^{59+\sum_jc_jm_j}=K\). Set \(L=2^{24}K\). The 16-dimensional
coefficient box then has side bit length `18757386`, and the number of points
is

\[
L^{16}=2^{16\cdot18757386}=2^{300118176}.
\]

The exact expansion factor and the final rational upper bound are calculated
by the script, not rounded floating-point values. The check verifies

\[
\frac{D(1+2^{-23})^{16}}{N-700000}
\leq\frac14-\frac{537847}{10^{12}}.
\]

## Why the construction is injective

The seven nonempty products of \(3,11,5\) are nonsquares, so the first three
radicals generate an eight-degree totally real multiquadratic field. Under
the conjugation that sends \(a\) to \(-a\),

\[
415^2-33\cdot79^2=-33728<0,
\]

so the displayed positive \(t\) cannot already lie in that real field. The
specified real embedding therefore gains another quadratic degree, and
adjoining \(i\) gives degree 32. Successive quadratic extensions give the
32 monomials their rational linear independence. The 16 even-parity masks
listed above contain 1 and are closed under multiplication and complex
conjugation after the defining relations are reduced.

Consequently distinct integer coefficient vectors in the box represent
distinct points after division by the common denominator. The program checks
the reduction and closure properties; the degree and linear-independence
argument is ordinary mathematics, not a Lean theorem or an enumeration of the
large point set.

## Congruence averaging

For each ordered public congruence \(S\mathrel{\cong}T\), the program finds
the exact isometry

\[
h(z)=R\,J^f z+b,\qquad f\in\{0,1\},
\]

by matching the first two corresponding points and then checking every
correspondence. Here \(J\) is complex conjugation. With
\(\zeta=(1+ia)/2\), every rotation is decomposed as
\[
R=\zeta^k g_j^{s_j}
\]
for one of the 19 generators above, or is a pure sixth root. The public
ordered correspondence is essential: treating either side as an unordered
set would lose the map being averaged.

Choose \(u\) uniformly modulo 6, \(e\) uniformly modulo 2, and each
\(n_j\) uniformly from \([-m_j,m_j]\cap\mathbb Z\), and set

\[
A=\zeta^u\prod_j g_j^{n_j}J^e.
\]

For \(H=RJ^f\), right multiplication transforms the sampled indices as
\(u\mapsto u+(-1)^e k\), \(e\mapsto e\oplus f\), and
\(n_j\mapsto n_j+(-1)^e s_j\). Each target parity has exactly one source
parity, the sixth-root index is permuted, and one layer of the integer
interval is replaced. Thus a function with values in \([0,q]\) changes
expectation by at most \(q/(2m_j+1)\), even when different indices represent
the same orthogonal map. The pure sixth-root group has zero loss. Weighting
the groups gives the checked error budget \(E<700000\).

## The truncated box and full-group translation

The common denominator
\[
Q=d_0\prod_jd_j^{m_j}
\]
makes every \(Av\) and every \(Ab\) have integer coefficients in the basis
\(\mathcal B/Q\), with absolute value at most \(K\). Use the integer lattice
\(\Lambda=Q^{-1}\mathbb Z\mathcal B\), let
\[
Y=[0,L)^{16},\qquad C=[-K,L+K)^{16},
\]
and regard the box coordinates as lattice coordinates.

For an independent set \(B\subseteq Y\), extend its indicator by zero outside
\(Y\). For a nonempty finite label set \(S\) and any orthogonal map
\(U\), define

\[
F_S(U)=\frac{1}{|C|}
 \left|\{x\in\Lambda:x+US\subseteq B\}\right|.
\]

Fixing one point of \(S\) gives \(0\leq F_S(U)\leq |B|/|C|\). For \(U=A\),
all contributing translations lie in \(C\), and each single vertex is hit by
exactly \(|B|\) translations. For a congruence with translation \(b\), the
change of variables \(x\mapsto x+Ab\) over the full additive group gives
\[
F_T(A)=F_S(AH).
\]
This identity remains valid when \(AH\) sends a label outside the coefficient
truncation: the function is defined on the full lattice and the indicator of
\(B\) is zero outside \(Y\). The proof therefore does not assume that the
translated configuration stays inside \(C\); \(C\) is only the finite
sampling window needed for the \(A\)-side single-vertex count.

For each independent atom \(I\), the checked dual says
\(N\,1_{\{p\}\subseteq I}\leq D+\sum_rw_r
(1_{S_r\subseteq I}-1_{T_r\subseteq I})\).
Every supplied side is nonempty. Applying this inequality to the pulled-back
independent set and taking the expectation, the translation identity and
the \([0,q]\) error bound give
\[
Nq\leq D+Eq,\qquad q=\frac{|B|}{|C|}.
\]
This also holds when \(q=0\).
Since \(|C|/|Y|=(1+2^{-23})^{16}\), the displayed bound follows.

## Evidence boundary

The Python checks establish the public input hashes, the G29 finite geometry
and dual inequalities, the 19 grouped generators, the exact denominator and
height bounds, the error budget, and the final rational inequality. They do
not enumerate \(Y\), its edges, or its independent sets; the finite box and
averaging argument are not a Lean kernel proof. The result does not determine
the ordinary fractional chromatic number of G29, does not add an external
amplification theorem, and does not give a new ordinary plane chromatic bound,
six-color obstruction, spectral record, density record, or priority claim.

The source attribution is limited to the public G29 inputs and references
listed in [References](REFERENCES.md). No new third-party data or serialized
research input is part of this note.
