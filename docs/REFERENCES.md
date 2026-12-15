# References

1. Konrad Mundinger, Sebastian Pokutta, Christoph Spiegel and Max Zimmer.
   *A Continuum of Six-Colorings of the Plane* (2024).
   <https://arxiv.org/abs/2404.05509>.
   Comparison used here: the paper reports `0.354 ≤ d ≤ 0.657` for
   `(1,1,1,1,1,d)` colorings.
2. Konrad Mundinger, Aldo Kiem, Sebastian Pokutta, Christoph Spiegel and Max Zimmer.
   *Coloring the Plane with Neural Networks* (ICML 2025), PMLR 267:44618–44635.
   <https://proceedings.mlr.press/v267/mundinger25a.html>.
   Context for computational discovery of geometric colorings; not an
   endorsement or verification of this repository.
3. Aubrey D. N. J. de Grey. *The chromatic number of the plane is at least 5*
   (2018). <https://arxiv.org/abs/1804.02385>.
   Context for the classical finite-graph constructions and the included
   verification infrastructure.

4. Georgy Sokolov and Vsevolod Voronov.
   *On the Chromatic Number of the Plane for Map-Type Colorings* (2025), v1.
   <https://arxiv.org/abs/2502.01958v1>.
   §6, Propositions 9–11 and Corollary 3 are the starting point for the
   unit-arc analysis. Theorem 1 assumes finite boundary intersections with
   unit circles. Theorem 2 covers polygonal maps.

5. Ákos Dúcz and Dániel Varga.
   *A unit-distance graph in the plane with independence ratio below 1/4*
   (2026), arXiv:2606.28157v1, §4.
   <https://arxiv.org/abs/2606.28157v1>.
   G29 coordinates and the existing geometric fractional certificate used by
   the verifier and the derived effective-box note. Section 4 already gives
   existence of a finite unit-distance graph with independence ratio below
   `1/4`; the box note does not claim that existence as new.
   Author attachment: <https://users.renyi.hu/~akos/ep1070/data/snail.zip>.
6. Máté Matolcsi, Imre Z. Ruzsa, Dániel Varga and Pál Zsámboki.
   *The fractional chromatic number of the plane is at least 4* (2025),
   arXiv:2311.10069v4, Definition 2 and Section 3, Theorems 1–2.
   <https://arxiv.org/abs/2311.10069v4>.
   Source of the 27-point coordinate table used inside G29 and background for
   the earlier Følner averaging and discrete-cube amplification. The external
   amplification theorems are not checked by either script.
7. Charles O’Neill, Max Kirkby, Astra and Fable. *Six colours suffice for
   every unit-distance graph with at most 10,689 vertices or 245,510 edges*
   (24 November 2026). [Paper, code and wave profile](https://github.com/charlieoneill11/maths-releases/tree/9761a9be99c27b26535599505bf21f64d4a6296e/hadwiger-nelson).
   Theorem 3, the threshold test, Proposition 25 and Appendix B give the
   complete-wave inputs, locked-star method and formalization scope.
8. InfinitySpeed. [A finite Hadwiger–Nelson edge bound from repairing two bad edges](https://github.com/InfinitySpeed/mathematical-results/blob/41bbe4bfbb682a49623b8bc2572cd5f291360a7c/geometry/discrete-geometry/hadwiger-nelson/finite-six-colourability/TWO_CONFLICT_REPAIR.md).
   The main repair yields 245,590. The optional Fourier check and the
   accompanying `boost_edge.py` give 245,592 at `β = 8031/10^12`.

These references identify the comparison and background used by this snapshot.
They are not an exhaustive bibliography or a claim about the latest global
state of the problem.
