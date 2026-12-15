# Finite six-colorability and a fixed star test

Every finite unit-distance graph in the Euclidean plane with at most
**245,592 edges** admits a proper six-coloring. This is the optional
strengthened check in the InfinitySpeed repair of the O’Neill–Kirkby–Astra–Fable
bound of 245,510 edges ([references 7 and 8](REFERENCES.md)). We replay that
check and give an exact obstruction to improving it by changing weights
for **one fixed set of 56 thresholds**. The case of 245,593 edges remains
undecided here. Neither calculation changes a plane chromatic bound.

## Reproduce

Run `python3 -B tools/verify_star.py` with Python 3.11 or newer. This offline
check takes the wave probability, star credit and threshold vector as inputs.
It verifies the edge arithmetic and all 57 leading principal minors using
integer arithmetic with exact division. The determinant has 645 decimal
digits and residue `966791430` modulo `1000000007`.

For the full numerical replay, run these commands with `uv` and `curl`
from the project root. The script checks the three SHA-256 digests
in `INPUTS` before importing the upstream programs. Inspect the downloaded
code before running it. Keep Python assertions enabled.

```bash
wave_dir=$(mktemp -d)
uv venv --python python3 "$wave_dir/env"
uv pip install --python "$wave_dir/env/bin/python" python-flint==0.9.0
base=https://raw.githubusercontent.com/charlieoneill11/maths-releases/9761a9be99c27b26535599505bf21f64d4a6296e/hadwiger-nelson/code
for name in cap22_finite_edge.py cap22_finite_star.py cap22_finite_edge_profile.json
do
  curl -fsSL "$base/$name" -o "$wave_dir/$name" || exit 1
done
"$wave_dir/env/bin/python" -I -B tools/verify_star.py --upstream "$wave_dir"
```

The upstream programs carry the [MIT license](https://github.com/charlieoneill11/maths-releases/blob/9761a9be99c27b26535599505bf21f64d4a6296e/LICENSE).
The paper is CC BY 4.0. Data retain their applicable terms. No upstream
program, profile or repair file is distributed here. The replay relies on
the paper for the analytic inequalities and the original geometric routines
for the enclosures. It uses 100-bit ball arithmetic for the wave and Fourier
integrals, then exact integer and rational comparisons. Neither the sharper
wave quadrature nor the repair or matrix argument is verified by Lean here.

## Why the edge guarantee follows

Suppose a finite graph with `m` unit edges has no proper six-coloring.
For any assignment of six labels write `X` for the number of monochromatic
edges. Let `L_v` indicate that all six labels occur among the neighbors of
`v`, let `L = Σ L_v`, and let `C_v` count neighbors with the label of `v`.

Then `X + L ≥ 3`. Indeed, `X = 0` is impossible. If `X = 1`, both endpoints
must have `L_v = 1`, since otherwise a missing neighbor label repairs the
edge. If `X = 2` and `L = 0`, recolor the common endpoint if the edges meet.
For disjoint edges choose two nonadjacent endpoints, one from each edge,
and recolor them simultaneously with missing labels. Such a pair exists
because otherwise the four vertices form a unit `K₄`. The two possible
common unit neighbors of a unit edge are `√3` apart. This proves the
inequality, since `X ≥ 3` needs no repair.

Randomly rotate and translate the graph uniformly in angle and modulo the
periods of the complete wave. The wave and locked-star estimates give
`E X ≤ m p_E` and `E(C_v − L_v) ≥ β deg(v)`. Since `Σ C_v = 2X`,

```text
1 ≤ E(X + L)/3 = E X − Σ E(C_v − L_v)/3 ≤ m (p_E − 2β/3).
```

The 2,048 profile intervals give 524,288 quadrature midpoints and mean
slice error bound `1/412316860416`. Using `p_E = 2038573446989/500000000000000000`
and the repair script’s `β = 8031/10^12` gives coefficient
`2035896446989/500000000000000000`. Multiplication by 245,592 gives a
strict contradiction. The repair with the original `β = 8/10^9` gives
245,590. The pinned `boost_edge.py` checks only the strengthened value.

## Star thresholds and the fixed obstruction

Here `d` denotes vertex degree. The check uses all 14,464 Fourier boxes at
`d = 23`, which suffices for `1 ≤ d ≤ 23` since the required Fejér lower
bound `57/d − 1` decreases with `d`. Degree zero is immediate. For degrees
24 through 27 it uses 14,148 Fourier boxes outside the rectangle tiled by
252 native boxes, adding the native credit `Z_d`. For `d ≥ 28` that credit
alone suffices because it is nondecreasing and
`Z_28 = 10356541361/923677693607000000`.

The strict edge test for 245,593 would require `β > β₀ = 3(p_E − 1/245593)/2`.
Fix `β* = β₀ + 10^-15 = 1978105944701431/245593000000000000000000`,
`d = 24` and `K = 56`. Subtract `Z_24 = 184767143/554206616164200000`.
For each frequency `k`, `STEPS` in the checker gives the first integer `s_k`
for which

```text
2 Σ A max(0, 10^5 μ + s_k h_k) ≥ (β* − Z_24) × 923677693607 × 10^15.
```

Here the sum uses the outside boxes, `A` is area in units of `10^-12`,
and `μ` and `h_k ≥ 0` are the upstream integer lower bounds
scaled by `10^10`. The replay checks each crossing and its predecessor.
Set `t_k = s_k/10^5` and `t_0 = 1`. By the threshold lemma, a star failing
the target excess would have `|u_k| ≤ t_k` for its normalized direction
moments `u_k = Σ exp(i k θ_j)/d`.

Take a nonzero real symmetric positive semidefinite matrix `G` indexed by
`0,…,56`. Its trigonometric polynomial `P(θ) = Σ G_ij exp(i(i−j)θ)` is
nonnegative by the Gram representation. Averaging over all ordered pairs
of directions gives

```text
Σ_(i,j) G_ij |u(abs(i−j))|² = Σ_(r,s) P(θ_r − θ_s)/d² ≥ P(0)/d.
```

The diagonal direction pairs give the lower bound. To substitute the
thresholds for the moments in an upper bound, require each lag sum
`g_k = Σ_i G_(i,i+k) ≥ 0` for `1 ≤ k ≤ 56`. Individual entries can be
signed. A contradiction at degree 24 would require `tr(MG) < 0`, where

```text
s_0 = 10^5,    M_ij = 24 s(abs(i−j))² − 10^10.
```

The leading minors certify that `M` is positive definite. Hence
`tr(MG) > 0` by decomposing `G` into positive multiples of rank-one
projections. This excludes every admissible `G`, including `G = aaᵀ`
for nonzero real weights with nonnegative lag sums. It excludes only this
threshold substitution test. It does not rule out other values of `β`,
finer thresholds, different boxes or frequencies, or stronger constraints
on the actual directions.
