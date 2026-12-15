# Verification status and limitations

The [finite star note](FINITE_STAR.md) reproduces the external 245,592-edge
six-colorability guarantee for finite plane unit-distance graphs. The full
replay uses upstream geometry and ball arithmetic. The offline check uses
exact integers and rationals for the endpoint and a positive definite
57-by-57 matrix. It excludes the specified Gram test with nonnegative lag
sums for one threshold vector at `β*`, degree 24 and `K=56`. It gives no
decision at 245,593 edges and no new plane bound or Lean theorem.

The [2026-12-12 G29 verifier](G29_GEOMETRIC_FRACTIONAL.md) independently checks
the existing Dúcz–Varga geometric fractional dual: 29 distinct points, all 406
pairs, 51 unit edges, 16,859 given valid congruences and all 498,168 atom
inequalities. It proves the finite geometric fractional lower bound
`4000716307/1000000018 > 4.0007` by exact rational geometry and bounded integer
accumulation. This is Python/NumPy evidence, not a new Lean theorem, ordinary
fractional bound for the same graph, or a new plane chromatic bound. External
amplification results are excluded.

The [effective-box note](G29_EFFECTIVE_BOX.md) derives a finite, non-enumerated
box from those same public G29 coordinates, ordered congruences, and dual
weights. Its public checker verifies 19 grouped parameters, the common
denominator and coefficient height, the exact exponent
`|Y| = 2^300118176`, and
`alpha(Y)/|Y| <= 1/4 - 537847/10^12`. The field-degree, injectivity, and
full-group translation steps are ordinary mathematics; the checker does not
enumerate the box or its edges. This is not a new Lean theorem, ordinary
fractional value for G29, density or spectral record, or whole-plane
chromatic bound.

Initial snapshot date: 2026-12-03 (Asia/Shanghai). Continuum-chain update
prepared on 2026-12-05 from the source snapshot committed on 2026-12-04.

The [2026-12-06 research note](RESEARCH_UPDATE_2026-12-06.md) records a
research-stage ordinary-mathematics advance in a separate analytic route. It
does not change the verified claims below: the downstream contradiction,
standard-real Lean bridge and ordinary `d = 1` result remain open.

The [2026-12-07 annulus result](ANNULUS_714.md) adds an independently checked
finite four-chromatic subgraph inside a specified open annulus. It does not
change the interval theorem's formalization scope or the whole-plane bounds.

The [2026-12-08 phase-family result](PHASE_FAMILY_69.md) adds the complete
unit-distance and coincidence classification for a specified 69-label family
on its full `x>0` positive-root domain. It is exact computational verification
with an explicit SymPy dependency, rather than a new Lean theorem.

The [2026-12-09 unit-arc result](UNIT_ARC_BANDS.md) gives a conditional
exclusion for nearby complementary three-color centers in locally finite
Jordan maps with unit circular arcs. Both transverse intersections require
at least four incident open-face colors. The accompanying exact replay
checks a local geometry example. The general arc-map recoloring problem
remains open.

The [2026-12-10 local recoloring note](LOCAL_RECOLORING_LIMITATION.md) gives
an exact four-disk witness where a true local two-color switch has no joining
edge of those colors, and proves a conditional endpoint-distance lemma when
the same connected open faces can be tracked to the endpoints. Its rational
checker covers the local incidences and distance margins. This does not close
the global candidate-avoidance argument or change a plane chromatic bound.

## Evidence levels

1. Candidate search parameters are the JSON files under `data/track_b/`.
   Their inherited `exact_verification` fields come from a floating-point
   geometry routine. That field name alone is not an exact proof.
2. `tools/verify_release.py` rationalizes those parameters and runs exact
   `fractions.Fraction` certificate checks. Rounding proposes a certificate;
   successful exact checks validate the resulting rational construction.
3. The four `OffDiagSixLower*` / `OffDiagSixUpper*` Lean modules contain the
   endpoint rational certificates and use kernel `decide` to check them.
4. `tools/export_lean_continuum_chain.py --check` reconstructs the 13 selected
   overlapping interval certificates from the published JSON inputs and checks
   the generated Lean sources byte for byte. `ContinuumWorldRecord.lean` proves
   the open interval `319/1000 < d < 1323/2000` by chaining those certificates.
5. The endpoint and interval coloring theorems invoke the general
   periodic-cluster soundness theorem over a custom `ArchOrderedField`. A
   standard `Real` instance and a bridge to standard Euclidean distance remain
   to be supplied.
6. `tools/verify_local_recoloring.py` checks exact rational bounds and local
   incidences for the four-disk witness. The conditional endpoint-distance
   argument is ordinary mathematics, not a Lean theorem or a full-plane result.
7. `tools/verify_g29_box.py` reuses the public G29 verifier's checked points,
   ordered congruence labels, and integer weights. It checks the 19 grouped
   parameter rows and exact rational bounds; the finite box construction and
   its averaging proof are not machine enumeration or Lean formalization.

The original snapshot contained Lean endpoint certificates for `0.330` and
`0.660`. The public generator also exports the checked `0.320` and `0.6615`
constructions into their own Lean modules. The complete library is built by the
repository's verification workflow.

## Logical assumptions

No custom axioms or proof placeholders are intended. Standard Lean logical
axioms such as `propext`, `Classical.choice` and `Quot.sound` are permitted;
“no custom axioms” does not mean “axiom-free”. The endpoint modules print their
axiom dependencies when checked.

The 13 interval certificate checks and the chain-link theorem depend on
`propext`; the final interval coloring theorem depends on `propext`,
`Classical.choice` and `Quot.sound`. The inherited module name
`ContinuumWorldRecord` is an identifier, not evidence of global priority.

## Finite graph

The 1,614-vertex example includes exact coordinates in
`Q(sqrt(3),sqrt(5),sqrt(7),sqrt(11))`, 9,953 unit-distance edges, a five-color
witness, and a four-color CNF with a text LRAT certificate compressed using
gzip. The independent Python verifier checks the positive-hint RUP subset of
LRAT used by this certificate. It rejects unsupported RAT steps.

The CNF includes valid symmetry breaking that pins distinct colors to vertices
of a clique. The verifier checks the graph encoding and this condition before
checking the proof. The finite-graph certificate is not claimed to have been
embedded in a complete Lean proof.

## Finite annulus graph

The 714-point selection from the existing public graph has 1,779 unit edges.
`python3 -B tools/verify_annulus.py` checks every one of the 254,541 unordered
pairs, the stored four-coloring, the unrestricted three-color CNF and its
positive-hint RUP proof. The graph therefore has chromatic number exactly
four. It lies in the open annulus centered at `(-1/16,-1/8)` with radii
`597/1000` and `1403/1000`, which consequently cannot be three-colored.

The same checker verifies 714 pairwise disjoint vertex disks of radius
`1/2500` contained in the annulus, using rational outward bounds. A separate
ordinary integration argument in [the result note](ANNULUS_714.md) gives the
stated area bound for Borel proper colorings. Neither that area argument nor
the finite-graph certificate is claimed as a new Lean theorem. A
four-coloring of the entire annulus is not supplied.

## Phase-family geometry

`tools/verify_phase_family.py all` checks all 2,346 label pairs for both unit
distance and coincidence. It verifies 355 reduced equations, 120 rational
irreducible factors, complete Sturm coverage and 286 substitutions into the
original positive-root branch. There are 24 exceptional phases and 25 open
intervals; every open interval has 69 distinct points and the same 201 unit
edges. At exceptional phases, the complete coincidence relation is closed
before the geometric graph and its edges are counted. At `phi=±pi/6`, for
example, 69 labels represent 21 points with 45 geometric edges.

The checker reconstructs the coordinates from the public formulas, checks the
separate fixed-phase representation, and uses independent Fraction polynomial
arithmetic for the classification evidence. SymPy supplies symbolic identities
and irreducibility checks. Eight explicit negative controls accompany the full
check. This trust boundary is different from Lean kernel verification.

This result classifies each phase's geometry only. It neither establishes
colorability at every phase nor verifies the cross-phase constraints needed
for a common assignment. No Borel measurability or full-plane trace/extension
statement follows from it. The endpoints `x=0` are excluded; the recorded
one-sided limits are not part of the theorem's domain.

## Claims outside this release

- No valid ordinary six-coloring (`d = 1`).
- No new lower or upper bound on the ordinary plane chromatic number.
- No smallest-five-chromatic-graph claim.
- No exhaustive world-record or priority claim.
- The Lean interval theorem is over the custom `ArchOrderedField` interface;
  it is not yet a standard-real formalization.
- No audit or endorsement of unrelated recent preprint claims.
- No claim that stochastic search can reproduce an identical discovery run;
  verification starts from the supplied fixed constructions.
