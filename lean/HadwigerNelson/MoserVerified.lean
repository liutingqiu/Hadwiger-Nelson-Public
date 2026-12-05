/-
Kernel-verified proof that the 7-vertex, 11-edge Moser spindle is an exact unit-distance
graph in Q(sqrt(3), sqrt(11)) and is not 3-colorable (chi >= 4).
Verified via pure kernel `decide` with ZERO axioms (no sorryAx, no ofReduceBool, no Classical.choice).
-/

import HadwigerNelson.Algebra
import HadwigerNelson.ColoringLRAT

namespace HadwigerNelson.MoserVerified

open HadwigerNelson.Algebra
open HadwigerNelson.Coloring

private def q (c0 c1 c2 c3 : Int) (den : Nat) : MQElem [3, 11] :=
  ⟨MQInt.ofCoeffs2 3 11 c0 c1 c2 c3, den⟩

def moserPts : Array (MQPoint [3, 11]) := #[
  ⟨q 0 0 0 0 1, q 0 0 0 0 1⟩,
  ⟨q 0 1 0 0 2, q 1 0 0 0 2⟩,
  ⟨q 0 1 0 0 2, q (-1) 0 0 0 2⟩,
  ⟨q 0 1 0 0 1, q 0 0 0 0 1⟩,
  ⟨q 0 5 (-1) 0 12, q 5 0 0 1 12⟩,
  ⟨q 0 5 1 0 12, q (-5) 0 0 1 12⟩,
  ⟨q 0 5 0 0 6, q 0 0 0 1 6⟩
]

def moserEdges : List (Nat × Nat) := [
  (0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3),
  (2, 3), (3, 6), (4, 5), (4, 6), (5, 6)
]

def moserRupProof : List (Nat × List Int × List Nat) := [
  (41, [-20, -21], [40, 37, 36, 39, 5, 6, 32]),
  (42, [-10, -3], [13, 10, 23, 26, 2, 3, 21]),
  (43, [-3, 12], [10, 13, 42, 4, 24, 27, 2, 3, 20]),
  (44, [-2, -21], [40, 37, 15, 18, 5, 6, 32]),
  (45, [-11, -1], [11, 8, 24, 27, 2, 3, 22]),
  (46, [-21], [31, 37, 40, 43, 44, 1, 14, 17, 5, 6, 33]),
  (47, [-20, -1], [17, 14, 36, 39, 5, 6, 34]),
  (48, [-1], [46, 8, 11, 45, 47, 7, 29, 4, 25, 28, 2, 3, 21]),
  (49, [-7, 11, 5], [20, 26, 2, 4, 25]),
  (50, [11, -2], [12, 9, 49, 3, 22, 28, 2, 4, 23]),
  (51, [-2], [46, 15, 18, 50, 30, 7, 35, 38, 5, 6, 34]),
  (52, [3], [51, 48, 1]),
  (53, [-6], [52, 10]),
  (54, [-9], [52, 13]),
  (55, [-15], [52, 16]),
  (56, [-18], [52, 19]),
  (57, [-10], [52, 42]),
  (58, [12], [52, 43]),
  (59, [-19], [55, 56, 35, 38, 5, 6, 33]),
  (60, [20], [59, 46, 7]),
  (61, [-11], [60, 30]),
  (62, [-14], [60, 36]),
  (63, [-17], [60, 39]),
  (64, [13], [62, 55, 5]),
  (65, [16], [63, 56, 6]),
  (66, [], [64, 65, 32])
]

theorem moser_all_unit_edges : allUnitEdges moserPts moserEdges = true := by
  decide

theorem moser_rup_valid :
    runRup (cnfToIndexed (coloringCNF 7 moserEdges 3)) moserRupProof = true := by
  decide

theorem moser_not_3_colorable :
    ¬ ∃ col : Fin 7 → Fin 3, ValidColoring col moserEdges :=
  not_colorable_of_pure_rup 7 moserEdges 3 moserRupProof moser_rup_valid

#print axioms moser_all_unit_edges
#print axioms moser_not_3_colorable

end HadwigerNelson.MoserVerified
