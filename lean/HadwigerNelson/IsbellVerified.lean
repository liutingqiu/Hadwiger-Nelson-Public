/-
Pure-kernel Lean 4 formalization of Isbell's periodic 7-coloring of the Euclidean plane
(upper bound χ(R²) ≤ 7), verified over any `ArchOrderedField R` via pure kernel `decide`.
Zero `sorry`, zero custom axioms, zero `native_decide` / `Lean.ofReduceBool`.
-/

import HadwigerNelson.PeriodicColoring

namespace HadwigerNelson.IsbellVerified

open HadwigerNelson.PeriodicColoring

private def q (n : Int) (d : Nat) : Q := ⟨n, d⟩
private def q2 (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Q2 := ⟨⟨n1, d1⟩, ⟨n2, d2⟩⟩

def isbellCert : PeriodicCert where
  k := 7
  dSqByColor := #[q 1 1, q 1 1, q 1 1, q 1 1, q 1 1, q 1 1, q 1 1]
  bSpanSqByColor := #[q 19 25, q 19 25, q 19 25, q 19 25, q 19 25, q 19 25, q 19 25]
  matA := ⟨q2 15 8 13 20, q2 3 8 39 20⟩
  sites := #[
    ⟨q2 0 1 0 1, q 0 1, 0⟩,
    ⟨q2 9 8 39 20, q 0 1, 1⟩,
    ⟨q2 15 8 39 20, q 0 1, 2⟩,
    ⟨q2 3 4 13 10, q 0 1, 3⟩,
    ⟨q2 3 2 13 10, q 0 1, 4⟩,
    ⟨q2 3 8 13 20, q 0 1, 5⟩,
    ⟨q2 9 8 13 20, q 0 1, 6⟩
  ]
  rNbr := 2
  rInner := 4
  rBox := 6
  rGap := 1
  lambdaMin := q 39 20
  bCornerSq := q 1183 100
  c0Bound := q 1183 100
  dInnerSq := q 1183 100
  cells := #[
    ⟨q2 0 1 0 1, #[
      ⟨q2 3 8 11 50, [((4, (-1), 0), q 7 7800), ((5, 0, 0), q 2243 7800)]⟩,
      ⟨q2 0 1 87 200, [((4, (-1), 0), q 2243 7800), ((5, 0, 0), q 7 7800)]⟩,
      ⟨q2 (-3) 8 11 50, [((6, (-1), 0), q 22 75)]⟩,
      ⟨q2 (-3) 8 (-11) 50, [((2, (-1), (-1)), q 2243 7800), ((3, 0, (-1)), q 7 7800)]⟩,
      ⟨q2 0 1 (-87) 200, [((2, (-1), (-1)), q 7 7800), ((3, 0, (-1)), q 2243 7800)]⟩,
      ⟨q2 3 8 (-11) 50, [((1, 0, (-1)), q 22 75)]⟩
    ]⟩,
    ⟨q2 9 8 39 20, #[
      ⟨q2 3 2 173 100, [((2, 0, 0), q 22 75)]⟩,
      ⟨q2 3 2 217 100, [((5, 0, 1), q 7 7800), ((6, 0, 1), q 2243 7800)]⟩,
      ⟨q2 9 8 477 200, [((5, 0, 1), q 2243 7800), ((6, 0, 1), q 7 7800)]⟩,
      ⟨q2 3 4 217 100, [((0, 0, 1), q 22 75)]⟩,
      ⟨q2 3 4 173 100, [((3, 0, 0), q 2243 7800), ((4, 0, 0), q 7 7800)]⟩,
      ⟨q2 9 8 303 200, [((3, 0, 0), q 7 7800), ((4, 0, 0), q 2243 7800)]⟩
    ]⟩,
    ⟨q2 15 8 39 20, #[
      ⟨q2 9 4 217 100, [((0, 1, 1), q 2243 7800), ((6, 0, 1), q 7 7800)]⟩,
      ⟨q2 15 8 477 200, [((0, 1, 1), q 7 7800), ((6, 0, 1), q 2243 7800)]⟩,
      ⟨q2 3 2 217 100, [((1, 0, 0), q 22 75)]⟩,
      ⟨q2 3 2 173 100, [((4, 0, 0), q 2243 7800), ((5, 1, 0), q 7 7800)]⟩,
      ⟨q2 15 8 303 200, [((4, 0, 0), q 7 7800), ((5, 1, 0), q 2243 7800)]⟩,
      ⟨q2 9 4 173 100, [((3, 1, 0), q 22 75)]⟩
    ]⟩,
    ⟨q2 3 4 13 10, #[
      ⟨q2 3 8 38 25, [((2, (-1), 0), q 22 75)]⟩,
      ⟨q2 3 8 27 25, [((5, 0, 0), q 2243 7800), ((6, 0, 0), q 7 7800)]⟩,
      ⟨q2 3 4 173 200, [((5, 0, 0), q 7 7800), ((6, 0, 0), q 2243 7800)]⟩,
      ⟨q2 9 8 27 25, [((4, 0, 0), q 22 75)]⟩,
      ⟨q2 9 8 38 25, [((0, 0, 1), q 7 7800), ((1, 0, 0), q 2243 7800)]⟩,
      ⟨q2 3 4 347 200, [((0, 0, 1), q 2243 7800), ((1, 0, 0), q 7 7800)]⟩
    ]⟩,
    ⟨q2 3 2 13 10, #[
      ⟨q2 15 8 38 25, [((1, 0, 0), q 7 7800), ((2, 0, 0), q 2243 7800)]⟩,
      ⟨q2 3 2 347 200, [((1, 0, 0), q 2243 7800), ((2, 0, 0), q 7 7800)]⟩,
      ⟨q2 9 8 38 25, [((3, 0, 0), q 22 75)]⟩,
      ⟨q2 9 8 27 25, [((0, 1, 0), q 7 7800), ((6, 0, 0), q 2243 7800)]⟩,
      ⟨q2 3 2 173 200, [((0, 1, 0), q 2243 7800), ((6, 0, 0), q 7 7800)]⟩,
      ⟨q2 15 8 27 25, [((5, 1, 0), q 22 75)]⟩
    ]⟩,
    ⟨q2 3 8 13 20, #[
      ⟨q2 0 1 43 100, [((0, 0, 0), q 2243 7800), ((1, 0, (-1)), q 7 7800)]⟩,
      ⟨q2 3 8 43 200, [((0, 0, 0), q 7 7800), ((1, 0, (-1)), q 2243 7800)]⟩,
      ⟨q2 3 4 43 100, [((6, 0, 0), q 22 75)]⟩,
      ⟨q2 3 4 87 100, [((2, (-1), 0), q 7 7800), ((3, 0, 0), q 2243 7800)]⟩,
      ⟨q2 3 8 217 200, [((2, (-1), 0), q 2243 7800), ((3, 0, 0), q 7 7800)]⟩,
      ⟨q2 0 1 87 100, [((4, (-1), 0), q 22 75)]⟩
    ]⟩,
    ⟨q2 9 8 13 20, #[
      ⟨q2 3 4 43 100, [((1, 0, (-1)), q 2243 7800), ((2, 0, (-1)), q 7 7800)]⟩,
      ⟨q2 9 8 43 200, [((1, 0, (-1)), q 7 7800), ((2, 0, (-1)), q 2243 7800)]⟩,
      ⟨q2 3 2 43 100, [((0, 1, 0), q 22 75)]⟩,
      ⟨q2 3 2 87 100, [((3, 0, 0), q 7 7800), ((4, 0, 0), q 2243 7800)]⟩,
      ⟨q2 9 8 217 200, [((3, 0, 0), q 2243 7800), ((4, 0, 0), q 7 7800)]⟩,
      ⟨q2 3 4 87 100, [((5, 0, 0), q 22 75)]⟩
    ]⟩
  ]
  seps := [
    ⟨0, 0, 0, 1, q2 25 1 72 1, q 783 25, q 23691 200, [(0, q 6628 43), (1, q 1628 43)], [(3, q 6628 43), (4, q 1628 43)]⟩,
    ⟨0, 0, 1, (-1), q2 27 1 (-31) 1, q 3389 200, q 12771 200, [(4, q 248 3), (5, q 692 33)], [(1, q 248 3), (2, q 692 33)]⟩,
    ⟨0, 0, 1, 0, q2 75 1 14 1, q 6241 200, q 2963 25, [(0, q 112 3), (5, q 5023 33)], [(2, q 5023 33), (3, q 112 3)]⟩,
    ⟨0, 0, 1, 1, q2 25 1 36 1, q 3459 200, q 26511 200, [(0, q 96 1), (5, q 109 11)], [(2, q 109 11), (3, q 96 1)]⟩,
    ⟨1, 1, 0, 1, q2 25 1 72 1, q 39969 200, q 14349 50, [(1, q 6628 43), (2, q 1628 43)], [(4, q 6628 43), (5, q 1628 43)]⟩,
    ⟨1, 1, 1, (-1), q2 27 1 (-31) 1, q (-1313) 100, q 1689 50, [(0, q 692 33), (5, q 248 3)], [(2, q 248 3), (3, q 692 33)]⟩,
    ⟨1, 1, 1, 0, q2 75 1 14 1, q 3572 25, q 46039 200, [(0, q 5023 33), (1, q 112 3)], [(3, q 5023 33), (4, q 112 3)]⟩,
    ⟨1, 1, 1, 1, q2 25 1 36 1, q 5781 50, q 5772 25, [(0, q 109 11), (1, q 96 1)], [(3, q 109 11), (4, q 96 1)]⟩,
    ⟨2, 2, 0, 1, q2 25 1 72 1, q 43719 200, q 30573 100, [(0, q 6628 43), (1, q 1628 43)], [(3, q 6628 43), (4, q 1628 43)]⟩,
    ⟨2, 2, 1, (-1), q2 27 1 (-31) 1, q 178 25, q 5403 100, [(4, q 248 3), (5, q 692 33)], [(1, q 248 3), (2, q 692 33)]⟩,
    ⟨2, 2, 1, 0, q2 75 1 14 1, q 19913 100, q 57289 200, [(0, q 112 3), (5, q 5023 33)], [(2, q 5023 33), (3, q 112 3)]⟩,
    ⟨2, 2, 1, 1, q2 25 1 36 1, q 13437 100, q 24963 100, [(0, q 96 1), (5, q 109 11)], [(2, q 109 11), (3, q 96 1)]⟩,
    ⟨3, 3, 0, 1, q2 25 1 72 1, q 14367 100, q 46161 200, [(4, q 6628 43), (5, q 1628 43)], [(1, q 6628 43), (2, q 1628 43)]⟩,
    ⟨3, 3, 1, (-1), q2 27 1 (-31) 1, q (-621) 200, q 8761 200, [(2, q 248 3), (3, q 692 33)], [(0, q 692 33), (5, q 248 3)]⟩,
    ⟨3, 3, 1, 0, q2 75 1 14 1, q 21131 200, q 19297 100, [(3, q 5023 33), (4, q 112 3)], [(0, q 5023 33), (1, q 112 3)]⟩,
    ⟨3, 3, 1, 1, q2 25 1 36 1, q 16569 200, q 39621 200, [(3, q 109 11), (4, q 96 1)], [(0, q 109 11), (1, q 96 1)]⟩,
    ⟨4, 4, 0, 1, q2 25 1 72 1, q 8121 50, q 49911 200, [(0, q 6628 43), (1, q 1628 43)], [(3, q 6628 43), (4, q 1628 43)]⟩,
    ⟨4, 4, 1, (-1), q2 27 1 (-31) 1, q 3429 200, q 12811 200, [(4, q 248 3), (5, q 692 33)], [(1, q 248 3), (2, q 692 33)]⟩,
    ⟨4, 4, 1, 0, q2 75 1 14 1, q 32381 200, q 12461 50, [(0, q 112 3), (5, q 5023 33)], [(2, q 5023 33), (3, q 112 3)]⟩,
    ⟨4, 4, 1, 1, q2 25 1 36 1, q 20319 200, q 43371 200, [(0, q 96 1), (5, q 109 11)], [(2, q 109 11), (3, q 96 1)]⟩,
    ⟨5, 5, 0, 1, q2 25 1 72 1, q 17499 200, q 17463 100, [(3, q 6628 43), (4, q 1628 43)], [(0, q 6628 43), (1, q 1628 43)]⟩,
    ⟨5, 5, 1, (-1), q2 27 1 (-31) 1, q 173 25, q 5383 100, [(1, q 248 3), (2, q 692 33)], [(4, q 248 3), (5, q 692 33)]⟩,
    ⟨5, 5, 1, 0, q2 75 1 14 1, q 6843 100, q 31149 200, [(2, q 5023 33), (3, q 112 3)], [(0, q 112 3), (5, q 5023 33)]⟩,
    ⟨5, 5, 1, 1, q2 25 1 36 1, q 5007 100, q 16533 100, [(2, q 109 11), (3, q 96 1)], [(0, q 96 1), (5, q 109 11)]⟩,
    ⟨6, 6, 0, 1, q2 25 1 72 1, q 21249 200, q 9669 50, [(3, q 6628 43), (4, q 1628 43)], [(0, q 6628 43), (1, q 1628 43)]⟩,
    ⟨6, 6, 1, (-1), q2 27 1 (-31) 1, q 2717 100, q 1852 25, [(1, q 248 3), (2, q 692 33)], [(4, q 248 3), (5, q 692 33)]⟩,
    ⟨6, 6, 1, 0, q2 75 1 14 1, q 3117 25, q 42399 200, [(2, q 5023 33), (3, q 112 3)], [(0, q 112 3), (5, q 5023 33)]⟩,
    ⟨6, 6, 1, 1, q2 25 1 36 1, q 3441 50, q 4602 25, [(2, q 109 11), (3, q 96 1)], [(0, q 96 1), (5, q 109 11)]⟩
  ]

instance : NeZero isbellCert.k := ⟨by decide⟩

theorem isbell_cert_valid : verifyPeriodicCert isbellCert = true := by
  decide

theorem isbell_7_coloring_valid (R : Type u) [ArchOrderedField R] (x y : R × R)
    (hsame : powerColoring isbellCert x = powerColoring isbellCert y) :
    distSqR x y ≠ evalQ (dSqOf isbellCert (powerColoring isbellCert x)) :=
  periodic_coloring_valid_of_cert isbellCert isbell_cert_valid R x y hsame

private theorem isbell_evalQ_one {R : Type u} [ArchOrderedField R] :
    evalQ (R := R) Q.one = ArchOrderedField.one := by
  have hdef : evalQ (R := R) Q.one =
      ArchOrderedField.mul (ArchOrderedField.ofInt (R := R) 1)
        (ArchOrderedField.inv (ArchOrderedField.ofInt (R := R) 1)) := rfl
  have h1 : ArchOrderedField.ofInt (R := R) 1 = ArchOrderedField.one :=
    ArchOrderedField.ofInt_one
  have hne : ArchOrderedField.one (R := R) ≠ ArchOrderedField.zero := by
    intro heq
    have hlt := ArchOrderedField.zero_lt_one (R := R)
    rw [heq] at hlt
    exact ((ArchOrderedField.lt_iff_le_not_le _ _).mp hlt).2 (ArchOrderedField.le_refl _)
  rw [hdef, h1]
  exact ArchOrderedField.mul_inv_cancel ArchOrderedField.one hne

private theorem isbell_dSqOf_eq_one (c : Fin isbellCert.k) : dSqOf isbellCert c = Q.one := by
  have hk : isbellCert.k = 7 := by decide
  rcases c with ⟨v, hv⟩
  have hv7 : v < 7 := hk ▸ hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | n + 7 => exact absurd hv7 (Nat.not_lt_of_ge (Nat.le_add_left 7 n))

theorem isbell_7_unit_avoiding (R : Type u) [ArchOrderedField R] (x y : R × R)
    (hsame : powerColoring isbellCert x = powerColoring isbellCert y) :
    distSqR x y ≠ ArchOrderedField.one := by
  have h := isbell_7_coloring_valid R x y hsame
  rwa [isbell_dSqOf_eq_one, isbell_evalQ_one] at h

#print axioms isbell_cert_valid
#print axioms isbell_7_coloring_valid
#print axioms isbell_7_unit_avoiding

end HadwigerNelson.IsbellVerified
