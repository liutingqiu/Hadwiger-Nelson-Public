# Hadwiger–Nelson: Reproducible Coloring Certificates

[中文说明](README.zh-CN.md)

A curated research snapshot containing explicit off-diagonal six-coloring
constructions, an exact rational certificate chain for a continuous interval,
Lean 4 proofs, and a separately checkable finite unit-distance graph.

For an **off-diagonal `(1,1,1,1,1,d)` coloring**, the first five colors avoid
distance `1` and the sixth avoids distance `d`. The ordinary six-coloring
problem requires `d = 1`.

**This repository does not solve the ordinary Hadwiger–Nelson problem.** Its
contribution is a collection of explicit constructions and reproducible
verification material for a related problem. We do not claim an independently
established global record, and the interval theorem is not yet instantiated
over the standard real plane.

## Included results

| Artifact | Parameter / size | Verification |
|---|---|---|
| Lower endpoint construction | `d = 33/100 = 0.330` | Rational certificate and Lean module |
| Upper endpoint construction | `d = 33/50 = 0.660` | Rational certificate and Lean module |
| Newer lower endpoint construction | `d = 8/25 = 0.320` | Rational certificate and Lean module |
| Newer upper endpoint construction | `d = 1323/2000 = 0.6615` | Rational certificate and Lean module |
| Continuum interval theorem | `319/1000 < d < 1323/2000` | 13 overlapping certificates and Lean theorem over `ArchOrderedField` |
| Finite five-chromatic unit-distance graph | 1,614 vertices, 9,953 edges | Exact edge checks, five-color witness, four-color CNF and RUP proof |
| Four-chromatic graph in an open annulus | 714 vertices, 1,779 edges; half-width `403/1000` | All-pairs exact geometry, four-color witness, three-color CNF and RUP proof |
| Positive-root phase family | 69 labels, 2,346 pairs; 24 exceptional phases and 25 open intervals | Exact unit-distance/coincidence classification, Sturm isolation and original-branch checks |
| Classical examples | Moser spindle and Isbell coloring | Included Lean modules |
| Published G29 geometric fractional dual | 29 vertices, 51 unit edges; bound `4000716307/1000000018 > 4.0007` | Independent exact finite verifier for the Dúcz–Varga certificate; NumPy required |
| Effective finite box derived from G29 | `2^300118176` points; `α(Y)/|Y| ≤ 1/4 − 537847/10^12` | Exact public parameter checker plus ordinary averaging/field argument; box not enumerated |
| [Finite six-colorability and a fixed star test](docs/FINITE_STAR.md) | At most 245,592 unit edges in the plane | Replay of an external guarantee and an exact obstruction for one degree-24 threshold vector |

The finite graph is a verification example; we do not claim it is the smallest
known five-chromatic graph. The interval theorem is an abstract Lean theorem
over the repository's custom `ArchOrderedField` interface. It does not include
an instance for the standard real numbers or a bridge to the usual Euclidean
plane.

**Formalization scope:** the periodic-coloring and interval theorems quantify
over the custom `ArchOrderedField` class. A Lean instance for the standard real
numbers and a bridge to standard Euclidean distance are not included. These are
remaining formalization tasks. The proofs use Lean's standard logical axioms,
with no custom axioms, `sorry`, or `native_decide`. See [status and limitations](docs/STATUS.md).

## Reproduce

The endpoint and finite-graph Python verifiers use only the standard library;
Python 3.11 or newer is recommended. No GPU, SAT solver, NumPy or PyTorch is
required. The separate phase-family verifier uses the pinned SymPy dependency.

```bash
python3 -B tools/verify_release.py
python3 -B tools/export_lean_continuum_chain.py --check
python3 -B tools/verify_finite.py
python3 -B tools/verify_annulus.py
python3 -B tools/verify_unit_arc_bands.py
python3 -B tools/verify_local_recoloring.py
python3 -B tools/verify_star.py
python3 -B -m unittest discover -s tests -v
python3 -B tools/check_public_files.py
```

The first two commands reconstruct the endpoint certificates and the 13-link
continuum chain with exact rational checks, then compare the generated Lean
source byte for byte. They can take several minutes.
Rounded margin values printed by that command are diagnostics; the checks
themselves use exact fractions. To deliberately regenerate the four derived
Lean files, run `python3 -B tools/verify_release.py --write`.

To check the [69-label phase family](docs/PHASE_FAMILY_69.md), install its
additional dependency in a local environment and run:

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-phase.txt
.venv/bin/python -B tools/verify_phase_family.py all
```

Install [Lean via elan](https://github.com/leanprover/elan), then run:

```bash
cd lean
lake build
```

The toolchain is pinned to **Lean 4.19.0**. No Mathlib dependency is required.
CI runs the Python checks and the Lean build independently.

The phase-family check is exact computational geometry, with no new Lean
theorem. It classifies all pairs at every phase of one specified family;
it supplies no common coloring across phases or extension to the plane.

The [G29 verifier](docs/G29_GEOMETRIC_FRACTIONAL.md) independently checks an
existing result of Dúcz and Varga. It reconstructs the paper coordinates and
checks all 498,168 finite dual inequalities. To run it, install the separate
`requirements-g29.txt` dependency and run `python3 -B tools/verify_g29.py`.
The bound is geometric fractional; it gives no new plane chromatic bound.
The [effective-box note](docs/G29_EFFECTIVE_BOX.md) uses the same public
coordinates, ordered congruences, and dual weights to check 19 grouped
rotation parameters, an exact side length, and the non-enumerated finite
box bound. Run `python3 -B tools/verify_g29_box.py` after the same dependency
setup. The box construction is an ordinary mathematical argument, not a
Lean theorem or a scan of its `2^300118176` points.

The [finite star check](docs/FINITE_STAR.md) verifies the endpoint arithmetic
and the fixed matrix offline. Recomputing the wave and thresholds requires
three pinned upstream files and `python-flint==0.9.0`. The obstruction
applies only to the specified weight and Gram test. The next edge count
remains uncertified here.

## Research context and provenance

Mundinger, Pokutta, Spiegel and Zimmer's *A Continuum of Six-Colorings of the
Plane* reports a range `0.354 ≤ d ≤ 0.657`. The four endpoint constructions here
lie beyond one or the other end of that reported range. This numerical
comparison does not establish exhaustive priority over all subsequent work.
See [references](docs/REFERENCES.md).

The [2026-12-09 unit-arc note](docs/UNIT_ARC_BANDS.md) proves that the two
unit circles of nearby three-color vertices with complementary color groups
must intersect at points with at least four incident open-face colors. The
note gives the map hypotheses and includes a separate exact geometry replay.
The [local recoloring note](docs/LOCAL_RECOLORING_LIMITATION.md) gives an
exact four-disk witness showing that a true two-color switch need not produce
a traceable edge of those colors. It also states a conditional endpoint
distance lemma with its same-face tracking hypothesis. Neither result gives a
full-plane coloring or a new chromatic bound.
The [2026-12-08 phase-family result](docs/PHASE_FAMILY_69.md) gives a complete
classification of unit distances and coincidences on its positive-root domain,
including an exact isolated extra-edge example that a finite scan can miss.
The [2026-12-07 annulus result](docs/ANNULUS_714.md) adds a separately checked
finite four-chromatic graph inside a specified annulus, with a quantitative
area consequence for Borel proper colorings. It gives no new chromatic bound
for the whole plane. The earlier
[2026-12-06 research note](docs/RESEARCH_UPDATE_2026-12-06.md) records a
separate analytic route at the ordinary-mathematics stage.

The repository contains selected material from research snapshots dated
**2026-12-03**, **2026-12-04**, **2026-12-07**, **2026-12-08**, **2026-12-09**,
**2026-12-10**, **2026-12-12**, **2026-12-13** and **2026-12-15**.
Public file hashes are recorded in [the source manifest](provenance/source-manifest.json), and the
machine-readable verification summary is in
[provenance/verification.json](provenance/verification.json).

Research exploration and implementation were assisted by Gemini. Independent
checks, release tooling and packaging were assisted by Codex. The repository
owner is responsible for the published claims. No reuse license has yet been
selected for this initial snapshot.
