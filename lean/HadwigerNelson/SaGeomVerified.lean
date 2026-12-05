/-
Exact Lean 4 kernel verification of:
  1) De Grey's 31-vertex, 72-edge core V31 embedded in Q(sqrt(3), sqrt(11)),
  2) Exact unit distance of the gluing edge (B_a, B_b) of G_1581 in Q(sqrt(3), sqrt(5), sqrt(7), sqrt(11)).
Verified via pure kernel `decide` (zero sorry, zero axioms).
-/

import HadwigerNelson.Algebra
import HadwigerNelson.ColoringLRAT

namespace HadwigerNelson.SaGeomVerified

open HadwigerNelson.Algebra

def v31Pts : Array (MQPoint [3, 11]) := #[
  ⟨⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 2 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 3 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 3 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 5 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 2 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 3 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 3 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-3) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-2) 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-5) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 1 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-2) 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-3) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-5) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-2) 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 0 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 1⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 (-1) 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-3) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 1 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-3) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 5 0 0 0, 2⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 2⟩⟩,
  ⟨⟨MQInt.ofCoeffs2 3 11 2 0 0 0, 1⟩, ⟨MQInt.ofCoeffs2 3 11 0 (-1) 0 0, 1⟩⟩
]

def v31Edges : List (Nat × Nat) := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3),
  (2, 8), (2, 12), (2, 13), (3, 4), (3, 13), (3, 16), (3, 17), (4, 5), (4, 17), (4, 20), (4, 21), (5, 6),
  (5, 21), (5, 24), (5, 25), (6, 9), (6, 25), (6, 26), (7, 8), (7, 9), (7, 10), (7, 29), (8, 10), (8, 11),
  (8, 12), (9, 26), (9, 29), (9, 30), (10, 11), (11, 12), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (14, 15),
  (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20), (20, 21), (20, 22), (21, 22), (21, 23),
  (21, 24), (22, 23), (23, 24), (24, 25), (24, 27), (25, 26), (25, 27), (25, 28), (26, 28), (26, 30), (27, 28), (29, 30)
]

def g1581_A : MQPoint [3, 5, 7, 11] :=
  ⟨⟨MQInt.ofCoeffs4 3 5 7 11 (-2) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0, 1⟩, ⟨MQInt.ofCoeffs4 3 5 7 11 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0, 1⟩⟩

def g1581_Ba : MQPoint [3, 5, 7, 11] :=
  ⟨⟨MQInt.ofCoeffs4 3 5 7 11 (-5) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0, 2⟩, ⟨MQInt.ofCoeffs4 3 5 7 11 0 0 0 0 3 0 0 0 0 0 0 0 0 0 0 0, 2⟩⟩

def g1581_Bb : MQPoint [3, 5, 7, 11] :=
  ⟨⟨MQInt.ofCoeffs4 3 5 7 11 (-3) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0, 2⟩, ⟨MQInt.ofCoeffs4 3 5 7 11 0 0 0 0 3 0 0 0 0 0 0 0 0 0 0 0, 2⟩⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem v31_all_unit_edges : allUnitEdges v31Pts v31Edges = true := by
  decide

theorem g1581_glue_Ba_Bb_unit : distSqEqOne g1581_Ba g1581_Bb = true := by
  decide

#print axioms v31_all_unit_edges
#print axioms g1581_glue_Ba_Bb_unit

end HadwigerNelson.SaGeomVerified
