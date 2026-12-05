/-
Pure-kernel Lean 4 formalization of periodic rational Power-Diagrams over any
Archimedean ordered field `R` (`ArchOrderedField R`, Mathlib-free).

Provides:
  * `ArchOrderedField R` (ordered field axioms + floor axioms, satisfied by `Rat` and `Real`)
  * Computable rational type `Q` (unreduced pairs with positive denominator check) and embedding `evalQ : Q → R`
  * Total periodic Power-Diagram coloring `powerColoring : PeriodicCert → R × R → Fin cert.k`
  * Farkas separating hyperplane + 2D Cauchy-Schwarz lower bound (`sep_distSq_gt`)
  * Gram matrix eigenvalue bound + square-root-free difference norm bound (`normSq_sub_gt_of_bounds`)
  * Sector triangulation & rational polygon containment (`polygon_containment_barycentric`)
  * Computable certificate checker `verifyPeriodicCert : PeriodicCert → Bool`
  * Main soundness theorem `periodic_coloring_valid_of_cert`:
      if `verifyPeriodicCert cert = true`, then for EVERY `[ArchOrderedField R]` and
      ALL `x y : R × R`, `powerColoring cert x = powerColoring cert y → distSqR x y ≠ evalQ (dSqOf cert (powerColoring cert x))`.

Zero `sorry`, zero custom axioms, zero `native_decide` / `Lean.ofReduceBool`.
-/

namespace HadwigerNelson.PeriodicColoring

/-- Mathlib-free typeclass for an Archimedean ordered field (e.g. `Rat` or `Real`). -/
class ArchOrderedField (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  ofInt : Int → R
  le : R → R → Prop
  lt : R → R → Prop
  floor : R → Int
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m : Int, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)
  zero_lt_one : lt zero one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b : R} (c : R), le a b → le (add c a) (add c b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  floor_le : ∀ x : R, le (ofInt (floor x)) x
  lt_floor_add_one : ∀ x : R, lt x (add (ofInt (floor x)) one)

section FieldOps

variable {R : Type u} [ArchOrderedField R]

scoped instance : Add R := ⟨ArchOrderedField.add⟩
scoped instance : Neg R := ⟨ArchOrderedField.neg⟩
scoped instance : Sub R := ⟨fun a b => ArchOrderedField.add a (ArchOrderedField.neg b)⟩
scoped instance : Mul R := ⟨ArchOrderedField.mul⟩
scoped instance : LE R := ⟨ArchOrderedField.le⟩
scoped instance : LT R := ⟨ArchOrderedField.lt⟩
scoped instance : OfNat R 0 := ⟨ArchOrderedField.zero⟩
scoped instance : OfNat R 1 := ⟨ArchOrderedField.one⟩

scoped instance : Std.Associative (α := R) (· + ·) := ⟨ArchOrderedField.add_assoc⟩
scoped instance : Std.Commutative (α := R) (· + ·) := ⟨ArchOrderedField.add_comm⟩
scoped instance : Std.Associative (α := R) (· * ·) := ⟨ArchOrderedField.mul_assoc⟩
scoped instance : Std.Commutative (α := R) (· * ·) := ⟨ArchOrderedField.mul_comm⟩

@[reducible] private def invR (a : R) : R := ArchOrderedField.inv a
@[reducible] private def ofIntR (n : Int) : R := ArchOrderedField.ofInt n
@[reducible] private def floorR (x : R) : Int := ArchOrderedField.floor x

private theorem add_comm_r (a b : R) : a + b = b + a := ArchOrderedField.add_comm a b
private theorem add_assoc_r (a b c : R) : a + b + c = a + (b + c) := ArchOrderedField.add_assoc a b c
private theorem zero_add_r (a : R) : (0 : R) + a = a := ArchOrderedField.zero_add a
private theorem add_neg_r (a : R) : a + -a = 0 := ArchOrderedField.add_neg a
private theorem mul_comm_r (a b : R) : a * b = b * a := ArchOrderedField.mul_comm a b
private theorem mul_assoc_r (a b c : R) : a * b * c = a * (b * c) := ArchOrderedField.mul_assoc a b c
private theorem one_mul_r (a : R) : (1 : R) * a = a := ArchOrderedField.one_mul a
private theorem left_distrib_r (a b c : R) : a * (b + c) = a * b + a * c := ArchOrderedField.left_distrib a b c
private theorem mul_inv_cancel_r (a : R) (h : a ≠ 0) : a * invR a = 1 := ArchOrderedField.mul_inv_cancel a h
private theorem ofInt_zero_r : ofIntR (R := R) 0 = 0 := ArchOrderedField.ofInt_zero
private theorem ofInt_one_r : ofIntR (R := R) 1 = 1 := ArchOrderedField.ofInt_one
private theorem ofInt_add_r (m n : Int) : ofIntR (R := R) (m + n) = ofIntR m + ofIntR n := ArchOrderedField.ofInt_add m n
private theorem ofInt_neg_r (m : Int) : ofIntR (R := R) (-m) = -(ofIntR m) := ArchOrderedField.ofInt_neg m
private theorem ofInt_mul_r (m n : Int) : ofIntR (R := R) (m * n) = ofIntR m * ofIntR n := ArchOrderedField.ofInt_mul m n
private theorem zero_lt_one_r : (0 : R) < 1 := ArchOrderedField.zero_lt_one
private theorem le_refl_r (a : R) : a ≤ a := ArchOrderedField.le_refl a
private theorem le_trans_r {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := ArchOrderedField.le_trans hab hbc
private theorem le_antisymm_r {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := ArchOrderedField.le_antisymm hab hba
private theorem le_total_r (a b : R) : a ≤ b ∨ b ≤ a := ArchOrderedField.le_total a b
private theorem lt_iff_r (a b : R) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := ArchOrderedField.lt_iff_le_not_le a b
private theorem add_le_add_left_r {a b : R} (c : R) (h : a ≤ b) : c + a ≤ c + b := ArchOrderedField.add_le_add_left c h
private theorem mul_pos_r {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := ArchOrderedField.mul_pos ha hb

private theorem sub_eq_add_neg_r (a b : R) : a - b = a + -b := rfl

private theorem add_zero_r (a : R) : a + 0 = a := by
  rw [add_comm_r, zero_add_r]

private theorem neg_add_self_r (a : R) : -a + a = 0 := by
  rw [add_comm_r, add_neg_r]

private theorem mul_one_r (a : R) : a * 1 = a := by
  rw [mul_comm_r, one_mul_r]

private theorem right_distrib_r (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_r, left_distrib_r, mul_comm_r c a, mul_comm_r c b]

private theorem add_left_cancel_r {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (-a + ·) h
  dsimp at h1
  rw [← add_assoc_r, ← add_assoc_r, neg_add_self_r, zero_add_r, zero_add_r] at h1
  exact h1

private theorem mul_zero_r (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib_r, zero_add_r, add_zero_r]
  exact add_left_cancel_r h

private theorem zero_mul_r (a : R) : (0 : R) * a = 0 := by
  rw [mul_comm_r, mul_zero_r]

private theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel_r (a := a)
  rw [h, add_neg_r]

private theorem neg_neg_r (a : R) : -(-a) = a :=
  (neg_eq_of_add_eq_zero (neg_add_self_r a)).symm

private theorem neg_add_r (a b : R) : -(a + b) = -a + -b := by
  symm
  apply neg_eq_of_add_eq_zero
  calc
    (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
    _ = 0 + 0 := by rw [add_neg_r, add_neg_r]
    _ = 0 := add_zero_r 0

private theorem neg_zero_r : -(0 : R) = 0 :=
  (neg_eq_of_add_eq_zero (add_zero_r (0 : R))).symm

private theorem sub_self_r (a : R) : a - a = 0 := add_neg_r a

private theorem neg_sub_r (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg_r, neg_add_r, neg_neg_r, add_comm_r, ← sub_eq_add_neg_r]

private theorem mul_neg_r (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by
    rw [← left_distrib_r, add_neg_r, mul_zero_r]
  exact neg_eq_of_add_eq_zero h

private theorem neg_mul_r (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm_r, mul_neg_r, mul_comm_r]

private theorem neg_mul_neg_r (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul_r, mul_neg_r, neg_neg_r]

private theorem left_distrib_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg_r, left_distrib_r, mul_neg_r, ← sub_eq_add_neg_r]

private theorem right_distrib_sub (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg_r, right_distrib_r, neg_mul_r, ← sub_eq_add_neg_r]

private theorem add_sub_cancel_r (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg_r, add_assoc_r, add_neg_r, add_zero_r]

private theorem sub_add_cancel_r (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg_r, add_assoc_r, neg_add_self_r, add_zero_r]

private theorem sub_sub_cancel_r (a b : R) : a - (a - b) = b := by
  rw [sub_eq_add_neg_r, neg_sub_r, sub_eq_add_neg_r]
  calc
    a + (b + -a) = b + (a + -a) := by ac_rfl
    _ = b := by rw [add_neg_r, add_zero_r]

private theorem sub_add_eq_sub_sub_r (a b c : R) : a - (b + c) = a - b - c := by
  rw [sub_eq_add_neg_r, neg_add_r, ← add_assoc_r, ← sub_eq_add_neg_r, ← sub_eq_add_neg_r]

private theorem sub_add_comm_r (a b c : R) : a - b + c = a + c - b := by
  rw [sub_eq_add_neg_r, sub_eq_add_neg_r]; ac_rfl

private theorem eq_of_add_neg_pair {a b t : R} (h : a = b + (t + -t)) : a = b := by
  rwa [add_neg_r, add_zero_r] at h

-- Order helpers
private theorem le_of_lt_r {a b : R} (h : a < b) : a ≤ b :=
  ((lt_iff_r a b).mp h).1

private theorem not_le_of_lt_r {a b : R} (h : a < b) : ¬ b ≤ a :=
  ((lt_iff_r a b).mp h).2

private theorem lt_irrefl_r (a : R) : ¬ a < a :=
  fun h => not_le_of_lt_r h (le_refl_r a)

private theorem ne_of_lt_r {a b : R} (h : a < b) : a ≠ b :=
  fun heq => by subst heq; exact lt_irrefl_r a h

private theorem ne_of_gt_r {a b : R} (h : a < b) : b ≠ a :=
  fun heq => (ne_of_lt_r h) heq.symm

private theorem lt_of_lt_of_le_r {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_r]
  refine ⟨le_trans_r (le_of_lt_r hab) hbc, fun hca => ?_⟩
  exact not_le_of_lt_r hab (le_trans_r hbc hca)

private theorem lt_of_le_of_lt_r {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_r]
  refine ⟨le_trans_r hab (le_of_lt_r hbc), fun hca => ?_⟩
  exact not_le_of_lt_r hbc (le_trans_r hca hab)

private theorem lt_trans_r {a b c : R} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le_r hab (le_of_lt_r hbc)

private theorem lt_or_eq_of_le_r {a b : R} (h : a ≤ b) : a < b ∨ a = b := by
  by_cases hba : b ≤ a
  · exact Or.inr (le_antisymm_r h hba)
  · exact Or.inl ((lt_iff_r a b).mpr ⟨h, hba⟩)

private theorem lt_or_ge_r (a b : R) : a < b ∨ b ≤ a := by
  cases le_total_r a b with
  | inl hab =>
    cases lt_or_eq_of_le_r hab with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr (heq ▸ le_refl_r b)
  | inr hba => exact Or.inr hba

private theorem add_le_add_right_r {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm_r a c, add_comm_r b c]
  exact add_le_add_left_r c h

private theorem add_le_add_r {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans_r (add_le_add_right_r hab c) (add_le_add_left_r b hcd)

private theorem add_lt_add_left_r {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_r]
  refine ⟨add_le_add_left_r c (le_of_lt_r h), fun hle => ?_⟩
  have h1 := add_le_add_left_r (-c) hle
  rw [← add_assoc_r, ← add_assoc_r, neg_add_self_r, zero_add_r, zero_add_r] at h1
  exact not_le_of_lt_r h h1

private theorem sub_nonneg_of_le_r {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right_r h (-a)
  rwa [add_neg_r] at h1

private theorem le_of_sub_nonneg_r {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right_r h a
  rw [zero_add_r, sub_add_cancel_r] at h1
  exact h1

private theorem sub_pos_of_lt_r {a b : R} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_right_r_aux h (-a)
  rwa [add_neg_r] at h1
where
  add_lt_add_right_r_aux {x y : R} (hxy : x < y) (c : R) : x + c < y + c := by
    rw [add_comm_r x c, add_comm_r y c]; exact add_lt_add_left_r hxy c

private theorem lt_of_sub_pos_r {a b : R} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_left_r h a
  rw [add_zero_r, add_comm_r a (b - a), sub_add_cancel_r] at h1
  exact h1

private theorem neg_le_neg_r {a b : R} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg_r
  rw [sub_eq_add_neg_r, neg_neg_r, add_comm_r, ← sub_eq_add_neg_r]
  exact sub_nonneg_of_le_r h

private theorem neg_nonneg_of_nonpos_r {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have := neg_le_neg_r h
  rwa [neg_zero_r] at this

private theorem nonpos_of_neg_nonneg_r {a : R} (h : 0 ≤ -a) : a ≤ 0 := by
  have := neg_le_neg_r h
  rwa [neg_zero_r, neg_neg_r] at this

private theorem mul_nonneg_r {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases lt_or_eq_of_le_r ha with
  | inl ha_pos =>
    cases lt_or_eq_of_le_r hb with
    | inl hb_pos => exact le_of_lt_r (mul_pos_r ha_pos hb_pos)
    | inr hb_zero => rw [← hb_zero, mul_zero_r]; exact le_refl_r 0
  | inr ha_zero => rw [← ha_zero, zero_mul_r]; exact le_refl_r 0

private theorem mul_le_mul_of_nonneg_left_r {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  apply le_of_sub_nonneg_r
  rw [← left_distrib_sub]
  exact mul_nonneg_r hc (sub_nonneg_of_le_r hab)

private theorem mul_le_mul_of_nonneg_right_r {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [mul_comm_r a c, mul_comm_r b c]
  exact mul_le_mul_of_nonneg_left_r hc hab

private theorem mul_lt_mul_of_pos_left_r {a b c : R} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  apply lt_of_sub_pos_r
  rw [← left_distrib_sub]
  exact mul_pos_r hc (sub_pos_of_lt_r hab)

private theorem sq_nonneg_r (a : R) : 0 ≤ a * a := by
  cases le_total_r 0 a with
  | inl h => exact mul_nonneg_r h h
  | inr h =>
    have hneg := neg_nonneg_of_nonpos_r h
    rw [← neg_mul_neg_r]
    exact mul_nonneg_r hneg hneg

private theorem sq_le_sq_of_nonneg_r {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  le_trans_r (mul_le_mul_of_nonneg_left_r ha hab)
    (mul_le_mul_of_nonneg_right_r (le_trans_r ha hab) hab)

private theorem lt_of_sq_lt_sq_of_nonneg_r {a b : R} (hb : 0 ≤ b) (hsq : a * a < b * b) :
    a < b := by
  cases lt_or_ge_r a b with
  | inl h => exact h
  | inr hba =>
    exfalso
    exact not_le_of_lt_r hsq (sq_le_sq_of_nonneg_r hb hba)

private theorem inv_pos_r {a : R} (ha : 0 < a) : 0 < invR a := by
  cases lt_or_ge_r 0 (invR a) with
  | inl hpos => exact hpos
  | inr hnonpos =>
    exfalso
    have hneg : 0 ≤ -invR a := neg_nonneg_of_nonpos_r hnonpos
    have hmul : 0 ≤ a * (-invR a) := mul_nonneg_r (le_of_lt_r ha) hneg
    rw [mul_neg_r, mul_inv_cancel_r a (ne_of_gt_r ha)] at hmul
    have h1 := nonpos_of_neg_nonneg_r hmul
    exact not_le_of_lt_r zero_lt_one_r h1

private theorem mul_inv_cancel_left_r {a : R} (ha : a ≠ 0) :
    invR a * a = 1 := by
  rw [mul_comm_r, mul_inv_cancel_r a ha]

private theorem ofInt_pos_natSucc (n : Nat) :
    0 < ofIntR (R := R) (Int.ofNat (n + 1)) := by
  induction n with
  | zero =>
    change 0 < ofIntR (R := R) 1
    rw [ofInt_one_r]
    exact zero_lt_one_r
  | succ k ih =>
    have hstep : Int.ofNat (k + 2) = Int.ofNat (k + 1) + 1 := rfl
    change 0 < ofIntR (R := R) (Int.ofNat (k + 2))
    rw [hstep, ofInt_add_r, ofInt_one_r]
    have hadd := add_lt_add_left_r (zero_lt_one_r (R := R)) (ofIntR (R := R) (Int.ofNat (k + 1)))
    rw [add_zero_r] at hadd
    exact lt_trans_r ih hadd

private theorem ofInt_pos_r {n : Int} (hn : 0 < n) :
    0 < ofIntR (R := R) n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => contradiction
    | succ m => exact ofInt_pos_natSucc m
  | negSucc k => contradiction

private theorem ofInt_nonneg_r {n : Int} (hn : 0 ≤ n) :
    0 ≤ ofIntR (R := R) n := by
  if hpos : 0 < n then
    exact le_of_lt_r (ofInt_pos_r hpos)
  else
    have hz : n = 0 := by omega
    rw [hz, ofInt_zero_r]
    exact le_refl_r 0

private theorem ofInt_le_r {m n : Int} (h : m ≤ n) :
    ofIntR (R := R) m ≤ ofIntR (R := R) n := by
  apply le_of_sub_nonneg_r
  rw [sub_eq_add_neg_r, ← ofInt_neg_r, ← ofInt_add_r]
  exact ofInt_nonneg_r (by omega)

private theorem ofInt_lt_r {m n : Int} (h : m < n) :
    ofIntR (R := R) m < ofIntR (R := R) n := by
  apply lt_of_sub_pos_r
  rw [sub_eq_add_neg_r, ← ofInt_neg_r, ← ofInt_add_r]
  exact ofInt_pos_r (by omega)

end FieldOps

/-! ## Computable Rationals `Q` and Soundness into `ArchOrderedField R` -/

/-- Unreduced rational number `num / den`. Validated certificates check `0 < den`. -/
structure Q where
  num : Int
  den : Nat
  deriving Repr, BEq, DecidableEq

structure Q2 where
  x : Q
  y : Q
  deriving Repr, BEq, DecidableEq

namespace Q

def zero : Q := ⟨0, 1⟩
def one : Q := ⟨1, 1⟩
def ofInt (n : Int) : Q := ⟨n, 1⟩
def posDen (a : Q) : Bool := decide (0 < a.den)
def neg (a : Q) : Q := ⟨-a.num, a.den⟩

def add (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩

def sq (a : Q) : Q := mul a a

def inv (a : Q) : Q :=
  match a.num with
  | Int.ofNat (k + 1) => ⟨(a.den : Int), k + 1⟩
  | Int.ofNat 0 => ⟨0, 1⟩
  | Int.negSucc k => ⟨-(a.den : Int), k + 1⟩

def div (a b : Q) : Q := mul a (inv b)

def eq (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def le (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def lt (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

end Q

namespace Q2

def zero : Q2 := ⟨Q.zero, Q.zero⟩
def ofInt (x y : Int) : Q2 := ⟨Q.ofInt x, Q.ofInt y⟩
def posDen (p : Q2) : Bool := Q.posDen p.x && Q.posDen p.y
def add (a b : Q2) : Q2 := ⟨Q.add a.x b.x, Q.add a.y b.y⟩
def neg (a : Q2) : Q2 := ⟨Q.neg a.x, Q.neg a.y⟩
def sub (a b : Q2) : Q2 := ⟨Q.sub a.x b.x, Q.sub a.y b.y⟩
def smul (c : Q) (a : Q2) : Q2 := ⟨Q.mul c a.x, Q.mul c a.y⟩
def dot (a b : Q2) : Q := Q.add (Q.mul a.x b.x) (Q.mul a.y b.y)
def det2 (a b : Q2) : Q := Q.sub (Q.mul a.x b.y) (Q.mul a.y b.x)
def normSq (a : Q2) : Q := dot a a
def distSq (a b : Q2) : Q := normSq (sub a b)
def eq (a b : Q2) : Bool := Q.eq a.x b.x && Q.eq a.y b.y

end Q2

section EvalQ

def evalQ {R : Type u} [ArchOrderedField R] (q : Q) : R :=
  ofIntR q.num * invR (ofIntR (q.den : Int))

def evalQ2 {R : Type u} [ArchOrderedField R] (p : Q2) : R × R :=
  (evalQ p.x, evalQ p.y)

private theorem posDen_iff {q : Q} : Q.posDen q = true ↔ 0 < q.den := by
  simp [Q.posDen]

private theorem den_pos_add {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (Q.add a b).den := by
  unfold Q.add
  split
  · exact ha
  · exact Nat.mul_pos ha hb

private theorem den_pos_neg {a : Q} (ha : 0 < a.den) : 0 < (Q.neg a).den := ha

private theorem den_pos_sub {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (Q.sub a b).den :=
  den_pos_add ha (den_pos_neg hb)

private theorem den_pos_mul {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (Q.mul a b).den :=
  Nat.mul_pos ha hb

private theorem den_pos_inv (a : Q) : 0 < (Q.inv a).den := by
  unfold Q.inv
  cases a.num with
  | ofNat n =>
    cases n with
    | zero => exact Nat.zero_lt_one
    | succ k => exact Nat.succ_pos k
  | negSucc k => exact Nat.succ_pos k

private theorem den_pos_div {a b : Q} (ha : 0 < a.den) : 0 < (Q.div a b).den :=
  den_pos_mul ha (den_pos_inv b)

private theorem posDen_add {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true) :
    Q.posDen (Q.add a b) = true :=
  posDen_iff.mpr (den_pos_add (posDen_iff.mp ha) (posDen_iff.mp hb))

private theorem posDen_neg {a : Q} (ha : Q.posDen a = true) :
    Q.posDen (Q.neg a) = true := ha

private theorem posDen_sub {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true) :
    Q.posDen (Q.sub a b) = true :=
  posDen_iff.mpr (den_pos_sub (posDen_iff.mp ha) (posDen_iff.mp hb))

private theorem posDen_mul {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true) :
    Q.posDen (Q.mul a b) = true :=
  posDen_iff.mpr (den_pos_mul (posDen_iff.mp ha) (posDen_iff.mp hb))

private theorem posDen_div {a b : Q} (ha : Q.posDen a = true) :
    Q.posDen (Q.div a b) = true :=
  posDen_iff.mpr (den_pos_div (posDen_iff.mp ha))

private theorem posDen_Q2_add {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q2.posDen (Q2.add a b) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at *
  exact ⟨posDen_add ha.1 hb.1, posDen_add ha.2 hb.2⟩

private theorem posDen_Q2_sub {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q2.posDen (Q2.sub a b) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at *
  exact ⟨posDen_sub ha.1 hb.1, posDen_sub ha.2 hb.2⟩

private theorem posDen_Q2_smul {c : Q} {a : Q2} (hc : Q.posDen c = true) (ha : Q2.posDen a = true) :
    Q2.posDen (Q2.smul c a) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at *
  exact ⟨posDen_mul hc ha.1, posDen_mul hc ha.2⟩

private theorem posDen_Q2_dot {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q.posDen (Q2.dot a b) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at ha hb
  exact posDen_add (posDen_mul ha.1 hb.1) (posDen_mul ha.2 hb.2)

private theorem posDen_Q2_normSq {a : Q2} (ha : Q2.posDen a = true) :
    Q.posDen (Q2.normSq a) = true :=
  posDen_Q2_dot ha ha

private theorem posDen_Q2_distSq {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q.posDen (Q2.distSq a b) = true :=
  posDen_Q2_normSq (posDen_Q2_sub ha hb)

private theorem ofNat_pos_in_R {R : Type u} [ArchOrderedField R] {d : Nat} (hd : 0 < d) :
    (0 : R) < ofIntR (d : Int) :=
  ofInt_pos_r (by omega)

private theorem ofNat_ne_zero_in_R {R : Type u} [ArchOrderedField R] {d : Nat} (hd : 0 < d) :
    ofIntR (R := R) (d : Int) ≠ 0 :=
  ne_of_gt_r (ofNat_pos_in_R hd)

private theorem evalQ_zero {R : Type u} [ArchOrderedField R] : evalQ (R := R) Q.zero = 0 := by
  simp [evalQ, Q.zero, ofInt_zero_r, zero_mul_r]

private theorem evalQ_ofInt {R : Type u} [ArchOrderedField R] (n : Int) :
    evalQ (R := R) (Q.ofInt n) = ofIntR n := by
  change ofIntR (R := R) n * invR (ofIntR ((1 : Nat) : Int)) = ofIntR n
  have h1 : ofIntR (R := R) ((1 : Nat) : Int) = 1 := ofInt_one_r
  have hinv1 : invR (1 : R) = 1 := by
    have h := mul_inv_cancel_r (1 : R) (ne_of_gt_r zero_lt_one_r)
    rwa [one_mul_r] at h
  rw [h1, hinv1, mul_one_r]

private theorem evalQ_neg {R : Type u} [ArchOrderedField R] (a : Q) :
    evalQ (R := R) (Q.neg a) = -(evalQ a) := by
  simp [evalQ, Q.neg, ofInt_neg_r, neg_mul_r]

private theorem mul_den_evalQ {R : Type u} [ArchOrderedField R] {a : Q} (ha : 0 < a.den) :
    ofIntR (a.den : Int) * evalQ (R := R) a = ofIntR a.num := by
  unfold evalQ
  have hinv : invR (ofIntR (R := R) (a.den : Int)) * ofIntR (a.den : Int) = 1 :=
    mul_inv_cancel_left_r (ofNat_ne_zero_in_R ha)
  calc
    ofIntR (a.den : Int) * (ofIntR a.num * invR (ofIntR (a.den : Int)))
        = ofIntR a.num * (invR (ofIntR (a.den : Int)) * ofIntR (a.den : Int)) := by ac_rfl
    _   = ofIntR a.num := by rw [hinv, mul_one_r]

private theorem evalQ_eq_div {R : Type u} [ArchOrderedField R] {a : Q} {x : R}
    (ha : 0 < a.den) (h : ofIntR (a.den : Int) * x = ofIntR a.num) :
    evalQ (R := R) a = x := by
  have h1 := congrArg (invR (ofIntR (R := R) (a.den : Int)) * ·) h
  dsimp only at h1
  have hinv : invR (ofIntR (R := R) (a.den : Int)) * ofIntR (a.den : Int) = 1 :=
    mul_inv_cancel_left_r (ofNat_ne_zero_in_R ha)
  rw [← mul_assoc_r, hinv, one_mul_r] at h1
  rw [evalQ, mul_comm_r, ← h1]

private theorem evalQ_add {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) :
    evalQ (R := R) (Q.add a b) = evalQ a + evalQ b := by
  unfold Q.add
  split
  · next heq =>
    have hdeq : a.den = b.den := beq_iff_eq.mp heq
    apply evalQ_eq_div (a := ⟨a.num + b.num, a.den⟩) ha
    change ofIntR (R := R) (a.den : Int) * (evalQ a + evalQ b) = ofIntR (a.num + b.num)
    rw [left_distrib_r, mul_den_evalQ ha]
    have hdb : ofIntR (R := R) (a.den : Int) * evalQ b = ofIntR b.num := by
      rw [hdeq]; exact mul_den_evalQ hb
    rw [hdb, ofInt_add_r]
  · apply evalQ_eq_div (Nat.mul_pos ha hb)
    have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := by
      change Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den; rfl
    change ofIntR (R := R) ((a.den * b.den : Nat) : Int) * (evalQ a + evalQ b) =
        ofIntR (a.num * (b.den : Int) + b.num * (a.den : Int))
    rw [hcast, ofInt_mul_r, left_distrib_r]
    have t1 : (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a =
        ofIntR (a.num * (b.den : Int)) := by
      calc
        (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a
            = (ofIntR (a.den : Int) * evalQ a) * ofIntR (b.den : Int) := by ac_rfl
        _   = ofIntR a.num * ofIntR (b.den : Int) := by rw [mul_den_evalQ ha]
        _   = ofIntR (a.num * (b.den : Int)) := (ofInt_mul_r _ _).symm
    have t2 : (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b =
        ofIntR (b.num * (a.den : Int)) := by
      calc
        (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b
            = (ofIntR (b.den : Int) * evalQ b) * ofIntR (a.den : Int) := by ac_rfl
        _   = ofIntR b.num * ofIntR (a.den : Int) := by rw [mul_den_evalQ hb]
        _   = ofIntR (b.num * (a.den : Int)) := (ofInt_mul_r _ _).symm
    rw [t1, t2, ← ofInt_add_r]

private theorem evalQ_sub {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) :
    evalQ (R := R) (Q.sub a b) = evalQ a - evalQ b := by
  rw [Q.sub, evalQ_add ha (den_pos_neg hb), evalQ_neg, sub_eq_add_neg_r]

private theorem evalQ_mul {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) :
    evalQ (R := R) (Q.mul a b) = evalQ a * evalQ b := by
  apply evalQ_eq_div (Nat.mul_pos ha hb)
  have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := by
    change Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den; rfl
  change ofIntR (R := R) ((a.den * b.den : Nat) : Int) * (evalQ a * evalQ b) = ofIntR (a.num * b.num)
  rw [hcast, ofInt_mul_r, ofInt_mul_r]
  calc
    (ofIntR (a.den : Int) * ofIntR (b.den : Int)) * (evalQ a * evalQ b)
        = (ofIntR (a.den : Int) * evalQ a) * (ofIntR (b.den : Int) * evalQ b) := by ac_rfl
    _   = ofIntR a.num * ofIntR b.num := by rw [mul_den_evalQ ha, mul_den_evalQ hb]

private theorem evalQ_inv {R : Type u} [ArchOrderedField R] {a : Q}
    (ha : 0 < a.den) (hnz : a.num ≠ 0) :
    evalQ (R := R) (Q.inv a) = invR (evalQ a) := by
  have han : evalQ (R := R) a ≠ 0 := by
    intro heq
    have hmul := mul_den_evalQ (R := R) ha
    rw [heq, mul_zero_r] at hmul
    cases Int.lt_or_gt_of_ne hnz with
    | inl hlt =>
      have := ofInt_lt_r (R := R) hlt
      rw [ofInt_zero_r, ← hmul] at this
      exact lt_irrefl_r (0 : R) this
    | inr hgt =>
      have := ofInt_lt_r (R := R) hgt
      rw [ofInt_zero_r, ← hmul] at this
      exact lt_irrefl_r (0 : R) this
  apply evalQ_eq_div (den_pos_inv a)
  unfold Q.inv
  cases hnum : a.num with
  | ofNat n =>
    cases n with
    | zero => exfalso; exact hnz hnum
    | succ k =>
      dsimp only
      have hmul := mul_den_evalQ (R := R) ha
      rw [hnum] at hmul
      calc
        ofIntR (R := R) (Int.ofNat (k + 1)) * invR (evalQ a)
            = (ofIntR (a.den : Int) * evalQ a) * invR (evalQ a) := by rw [← hmul]
        _   = ofIntR (a.den : Int) * (evalQ a * invR (evalQ a)) := by rw [mul_assoc_r]
        _   = ofIntR (a.den : Int) := by rw [mul_inv_cancel_r (evalQ a) han, mul_one_r]
  | negSucc k =>
    dsimp only
    have hmul := mul_den_evalQ (R := R) ha
    rw [hnum] at hmul
    have hneg : Int.negSucc k = -Int.ofNat (k + 1) := rfl
    rw [hneg, ofInt_neg_r] at hmul
    have hpos : ofIntR (R := R) (Int.ofNat (k + 1)) = -(ofIntR (a.den : Int) * evalQ a) := by
      rw [hmul, neg_neg_r]
    calc
      ofIntR (R := R) (Int.ofNat (k + 1)) * invR (evalQ a)
          = (-(ofIntR (a.den : Int) * evalQ a)) * invR (evalQ a) := by rw [hpos]
      _   = -(ofIntR (a.den : Int) * (evalQ a * invR (evalQ a))) := by rw [neg_mul_r, mul_assoc_r]
      _   = -(ofIntR (a.den : Int)) := by rw [mul_inv_cancel_r (evalQ a) han, mul_one_r]
      _   = ofIntR (-(a.den : Int)) := (ofInt_neg_r _).symm

private theorem evalQ_div {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) (hnz : b.num ≠ 0) :
    evalQ (R := R) (Q.div a b) = evalQ a * invR (evalQ b) := by
  rw [Q.div, evalQ_mul ha (den_pos_inv b), evalQ_inv hb hnz]

private theorem evalQ_eq_of_eq {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) (h : Q.eq a b = true) :
    evalQ (R := R) a = evalQ b := by
  simp only [Q.eq, decide_eq_true_eq] at h
  have hR := congrArg (ofIntR (R := R)) h
  rw [ofInt_mul_r, ofInt_mul_r, ← mul_den_evalQ ha, ← mul_den_evalQ hb] at hR
  have hR2 : (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a =
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b := by
    calc
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a
          = (ofIntR (a.den : Int) * evalQ a) * ofIntR (b.den : Int) := by ac_rfl
      _   = (ofIntR (b.den : Int) * evalQ b) * ofIntR (a.den : Int) := hR
      _   = (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b := by ac_rfl
  have hd : (0 : R) < ofIntR (a.den : Int) * ofIntR (b.den : Int) :=
    mul_pos_r (ofNat_pos_in_R ha) (ofNat_pos_in_R hb)
  have hinv := congrArg (invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * ·) hR2
  dsimp only at hinv
  have hcan : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      (ofIntR (a.den : Int) * ofIntR (b.den : Int)) = 1 :=
    mul_inv_cancel_left_r (ne_of_gt_r hd)
  have hL : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      ((ofIntR (a.den : Int) * ofIntR (b.den : Int)) * evalQ a) = evalQ a := by
    rw [← mul_assoc_r (invR _), hcan, one_mul_r]
  have hR' : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      ((ofIntR (a.den : Int) * ofIntR (b.den : Int)) * evalQ b) = evalQ b := by
    rw [← mul_assoc_r (invR _), hcan, one_mul_r]
  rw [hL, hR'] at hinv
  exact hinv

private theorem evalQ_le_of_le {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) (h : Q.le a b = true) :
    evalQ (R := R) a ≤ evalQ b := by
  simp only [Q.le, decide_eq_true_eq] at h
  have hR := ofInt_le_r (R := R) h
  rw [ofInt_mul_r, ofInt_mul_r, ← mul_den_evalQ ha, ← mul_den_evalQ hb] at hR
  have h1 : (ofIntR (R := R) (a.den : Int) * evalQ a) * ofIntR (b.den : Int) =
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a := by ac_rfl
  have h2 : (ofIntR (R := R) (b.den : Int) * evalQ b) * ofIntR (a.den : Int) =
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b := by ac_rfl
  rw [h1, h2] at hR
  have hd : (0 : R) < ofIntR (a.den : Int) * ofIntR (b.den : Int) :=
    mul_pos_r (ofNat_pos_in_R ha) (ofNat_pos_in_R hb)
  have hinv := mul_le_mul_of_nonneg_left_r (le_of_lt_r (inv_pos_r hd)) hR
  have hcan : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      (ofIntR (a.den : Int) * ofIntR (b.den : Int)) = 1 :=
    mul_inv_cancel_left_r (ne_of_gt_r hd)
  have hL : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      ((ofIntR (a.den : Int) * ofIntR (b.den : Int)) * evalQ a) = evalQ a := by
    rw [← mul_assoc_r (invR _), hcan, one_mul_r]
  have hR' : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      ((ofIntR (a.den : Int) * ofIntR (b.den : Int)) * evalQ b) = evalQ b := by
    rw [← mul_assoc_r (invR _), hcan, one_mul_r]
  rw [hL, hR'] at hinv
  exact hinv

private theorem evalQ_lt_of_lt {R : Type u} [ArchOrderedField R] {a b : Q}
    (ha : 0 < a.den) (hb : 0 < b.den) (h : Q.lt a b = true) :
    evalQ (R := R) a < evalQ b := by
  simp only [Q.lt, decide_eq_true_eq] at h
  have hR := ofInt_lt_r (R := R) h
  rw [ofInt_mul_r, ofInt_mul_r, ← mul_den_evalQ ha, ← mul_den_evalQ hb] at hR
  have h1 : (ofIntR (R := R) (a.den : Int) * evalQ a) * ofIntR (b.den : Int) =
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a := by ac_rfl
  have h2 : (ofIntR (R := R) (b.den : Int) * evalQ b) * ofIntR (a.den : Int) =
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b := by ac_rfl
  rw [h1, h2] at hR
  have hd : (0 : R) < ofIntR (a.den : Int) * ofIntR (b.den : Int) :=
    mul_pos_r (ofNat_pos_in_R ha) (ofNat_pos_in_R hb)
  have hinv := mul_lt_mul_of_pos_left_r (inv_pos_r hd) hR
  have hcan : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      (ofIntR (a.den : Int) * ofIntR (b.den : Int)) = 1 :=
    mul_inv_cancel_left_r (ne_of_gt_r hd)
  have hL : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      ((ofIntR (a.den : Int) * ofIntR (b.den : Int)) * evalQ a) = evalQ a := by
    rw [← mul_assoc_r (invR _), hcan, one_mul_r]
  have hR' : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      ((ofIntR (a.den : Int) * ofIntR (b.den : Int)) * evalQ b) = evalQ b := by
    rw [← mul_assoc_r (invR _), hcan, one_mul_r]
  rw [hL, hR'] at hinv
  exact hinv

end EvalQ

/-! ## 2D Geometry, Cauchy-Schwarz, Convexity, and Gram Bounds -/

section Geom2D

variable {R : Type u} [ArchOrderedField R]

def addR2 (a b : R × R) : R × R := (a.1 + b.1, a.2 + b.2)
def subR2 (a b : R × R) : R × R := (a.1 - b.1, a.2 - b.2)
def negR2 (a : R × R) : R × R := (-a.1, -a.2)
def smulR2 (c : R) (a : R × R) : R × R := (c * a.1, c * a.2)
def dotR (a b : R × R) : R := a.1 * b.1 + a.2 * b.2
def det2R (a b : R × R) : R := a.1 * b.2 - a.2 * b.1
def normSqR (a : R × R) : R := a.1 * a.1 + a.2 * a.2
def distSqR (a b : R × R) : R := (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2)
def orientR (p q r : R × R) : R := det2R (subR2 q p) (subR2 r p)

private theorem distSqR_comm (a b : R × R) : distSqR a b = distSqR b a := by
  simp only [distSqR]
  rw [← neg_sub_r b.1 a.1, ← neg_sub_r b.2 a.2, neg_mul_neg_r, neg_mul_neg_r]

private theorem distSqR_eq_normSq_sub (a b : R × R) :
    distSqR a b = normSqR (subR2 a b) := rfl

private theorem normSqR_nonneg (a : R × R) : 0 ≤ normSqR a := by
  have h := add_le_add_r (sq_nonneg_r a.1) (sq_nonneg_r a.2)
  rwa [add_zero_r] at h

private theorem evalQ2_add {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ2 (R := R) (Q2.add a b) = addR2 (evalQ2 a) (evalQ2 b) := by
  simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at ha hb
  exact Prod.ext (evalQ_add ha.1 hb.1) (evalQ_add ha.2 hb.2)

private theorem evalQ2_sub {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ2 (R := R) (Q2.sub a b) = subR2 (evalQ2 a) (evalQ2 b) := by
  simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at ha hb
  exact Prod.ext (evalQ_sub ha.1 hb.1) (evalQ_sub ha.2 hb.2)

private theorem evalQ2_neg (a : Q2) :
    evalQ2 (R := R) (Q2.neg a) = negR2 (evalQ2 a) :=
  Prod.ext (evalQ_neg a.x) (evalQ_neg a.y)

private theorem evalQ2_smul {c : Q} {a : Q2} (hc : Q.posDen c = true) (ha : Q2.posDen a = true) :
    evalQ2 (R := R) (Q2.smul c a) = smulR2 (evalQ c) (evalQ2 a) := by
  simp only [posDen_iff, Q2.posDen, Bool.and_eq_true] at hc ha
  exact Prod.ext (evalQ_mul hc ha.1) (evalQ_mul hc ha.2)

private theorem evalQ_dot {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ (R := R) (Q2.dot a b) = dotR (evalQ2 a) (evalQ2 b) := by
  simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at ha hb
  rw [Q2.dot, evalQ_add (den_pos_mul ha.1 hb.1) (den_pos_mul ha.2 hb.2),
      evalQ_mul ha.1 hb.1, evalQ_mul ha.2 hb.2]
  rfl

private theorem evalQ_det2 {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ (R := R) (Q2.det2 a b) = det2R (evalQ2 a) (evalQ2 b) := by
  simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at ha hb
  rw [Q2.det2, evalQ_sub (den_pos_mul ha.1 hb.2) (den_pos_mul ha.2 hb.1),
      evalQ_mul ha.1 hb.2, evalQ_mul ha.2 hb.1]
  rfl

private theorem evalQ_normSq {a : Q2} (ha : Q2.posDen a = true) :
    evalQ (R := R) (Q2.normSq a) = normSqR (evalQ2 a) :=
  evalQ_dot ha ha

private theorem evalQ_distSq {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ (R := R) (Q2.distSq a b) = distSqR (evalQ2 a) (evalQ2 b) := by
  rw [Q2.distSq, evalQ_normSq (posDen_Q2_sub ha hb), evalQ2_sub ha hb]
  rfl

private theorem sq_add_r (x y : R) : (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
  rw [left_distrib_r, right_distrib_r, right_distrib_r]; ac_rfl

private theorem sq_sub_r (x y : R) : (x - y) * (x - y) = (x * x + y * y) - (x * y + x * y) := by
  rw [sub_eq_add_neg_r, sq_add_r, neg_mul_neg_r, mul_neg_r, ← neg_add_r, ← sub_eq_add_neg_r]

private theorem two_mul_eq_add_self (x : R) : ofIntR (R := R) 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, ofInt_add_r, ofInt_one_r, right_distrib_r, one_mul_r]

private theorem four_mul_eq (x : R) :
    ofIntR (R := R) 4 * x = (x + x) + (x + x) := by
  have h4 : (4 : Int) = 2 * 2 := rfl
  rw [h4, ofInt_mul_r, mul_assoc_r, two_mul_eq_add_self, two_mul_eq_add_self]

/-- Lagrange identity in 2D: `(a·b)^2 + (a × b)^2 = ||a||^2 ||b||^2`. -/
private theorem lagrange_2d (a b : R × R) :
    dotR a b * dotR a b + det2R a b * det2R a b = normSqR a * normSqR b := by
  let x := a.1 * b.1
  let y := a.2 * b.2
  let z := a.1 * b.2
  let w := a.2 * b.1
  have hxy : x * y = z * w := by change (a.1 * b.1) * (a.2 * b.2) = (a.1 * b.2) * (a.2 * b.1); ac_rfl
  change (x + y) * (x + y) + (z - w) * (z - w) = (a.1 * a.1 + a.2 * a.2) * (b.1 * b.1 + b.2 * b.2)
  rw [sq_add_r, sq_sub_r, ← hxy, sub_eq_add_neg_r]
  have hcancel : (x * x + y * y) + (x * y + x * y) + ((z * z + w * w) + -(x * y + x * y)) =
      (x * x + y * y) + (z * z + w * w) := by
    calc
      (x * x + y * y) + (x * y + x * y) + ((z * z + w * w) + -(x * y + x * y))
          = (x * x + y * y) + (z * z + w * w) + ((x * y + x * y) + -(x * y + x * y)) := by ac_rfl
      _   = (x * x + y * y) + (z * z + w * w) := by rw [add_neg_r, add_zero_r]
  rw [hcancel]
  have hxx : x * x = (a.1 * a.1) * (b.1 * b.1) := by change (a.1 * b.1) * (a.1 * b.1) = _; ac_rfl
  have hyy : y * y = (a.2 * a.2) * (b.2 * b.2) := by change (a.2 * b.2) * (a.2 * b.2) = _; ac_rfl
  have hzz : z * z = (a.1 * a.1) * (b.2 * b.2) := by change (a.1 * b.2) * (a.1 * b.2) = _; ac_rfl
  have hww : w * w = (a.2 * a.2) * (b.1 * b.1) := by change (a.2 * b.1) * (a.2 * b.1) = _; ac_rfl
  rw [hxx, hyy, hzz, hww, left_distrib_r (a.1 * a.1 + a.2 * a.2), right_distrib_r, right_distrib_r]
  ac_rfl

private theorem cauchy_schwarz_sq (a b : R × R) :
    dotR a b * dotR a b ≤ normSqR a * normSqR b := by
  rw [← lagrange_2d a b]
  have := add_le_add_left_r (dotR a b * dotR a b) (sq_nonneg_r (det2R a b))
  rwa [add_zero_r] at this

/-- Separating hyperplane + Cauchy-Schwarz lower bound on `distSqR`. -/
theorem sep_distSq_gt (n z1 z2 : R × R) (L U dSq : R)
    (h1 : dotR n z1 ≤ L) (h2 : U ≤ dotR n z2) (hLU : L < U)
    (hn : 0 < normSqR n) (hgap : dSq * normSqR n < (U - L) * (U - L)) :
    dSq < distSqR z1 z2 := by
  have hdot : U - L ≤ dotR n (subR2 z2 z1) := by
    have heq : dotR n (subR2 z2 z1) = dotR n z2 - dotR n z1 := by
      simp only [dotR, subR2, left_distrib_r, sub_eq_add_neg_r, neg_add_r, mul_neg_r]; ac_rfl
    rw [heq]
    exact add_le_add_r h2 (neg_le_neg_r h1)
  have hdelta_pos : 0 < U - L := sub_pos_of_lt_r hLU
  have hsq : (U - L) * (U - L) ≤ dotR n (subR2 z2 z1) * dotR n (subR2 z2 z1) :=
    sq_le_sq_of_nonneg_r (le_of_lt_r hdelta_pos) hdot
  have hcs := cauchy_schwarz_sq n (subR2 z2 z1)
  have hprod : dSq * normSqR n < normSqR n * normSqR (subR2 z2 z1) :=
    lt_of_lt_of_le_r hgap (le_trans_r hsq hcs)
  rw [mul_comm_r dSq (normSqR n)] at hprod
  have hinv := mul_lt_mul_of_pos_left_r (inv_pos_r hn) hprod
  rw [← mul_assoc_r, ← mul_assoc_r, mul_inv_cancel_left_r (ne_of_gt_r hn), one_mul_r, one_mul_r] at hinv
  rwa [distSqR_comm, distSqR_eq_normSq_sub]

private theorem normSq_sub_expand (u v : R × R) :
    distSqR u v + (dotR u v + dotR u v) = normSqR u + normSqR v := by
  rw [distSqR, sq_sub_r, sq_sub_r]
  simp only [normSqR, dotR]
  apply eq_of_add_neg_pair (t := (u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2))
  simp only [sub_eq_add_neg_r, neg_add_r]
  ac_rfl

private theorem disc_identity (x y d : R) :
    (x + y - d) * (x + y - d) - ofIntR 4 * (x * y) =
    (x - y - d) * (x - y - d) - ofIntR 4 * (y * d) := by
  let u := x - d
  have h1 : x + y - d = u + y := by change x + y - d = x - d + y; rw [sub_add_comm_r]
  have h2 : x - y - d = u - y := by change x - y - d = x - d - y; simp only [sub_eq_add_neg_r]; ac_rfl
  have h3 : x = u + d := by change x = x - d + d; rw [sub_add_cancel_r]
  rw [h1, h2, sq_add_r u y, sq_sub_r u y]
  have hx : ofIntR (R := R) 4 * (x * y) =
      ((u * y + u * y) + (u * y + u * y)) + ofIntR (R := R) 4 * (y * d) := by
    rw [h3, right_distrib_r u d y, left_distrib_r (ofIntR 4), four_mul_eq (u * y), mul_comm_r d y]
  rw [hx]
  apply eq_of_add_neg_pair (t := u * y + u * y)
  simp only [sub_eq_add_neg_r, neg_add_r]
  ac_rfl

/-- Square-root-free lower bound on `||u - v||^2` from `||u||^2 ≥ U_sq` and `||v||^2 ≤ V_sq`. -/
theorem normSq_sub_gt_of_bounds (u v : R × R) (U_sq V_sq D_sq : R)
    (hu : U_sq ≤ normSqR u) (hv : normSqR v ≤ V_sq) (hd : 0 ≤ D_sq)
    (hpos : V_sq + D_sq < U_sq)
    (hdisc : ofIntR 4 * V_sq * D_sq < (U_sq - V_sq - D_sq) * (U_sq - V_sq - D_sq)) :
    D_sq < distSqR u v := by
  let x := normSqR u
  let y := normSqR v
  have hy0 : 0 ≤ y := normSqR_nonneg v
  have hxy_sub : 0 < x - y - D_sq := by
    have h1 : y + D_sq ≤ V_sq + D_sq := add_le_add_right_r hv D_sq
    have h2 : y + D_sq < x := lt_of_le_of_lt_r h1 (lt_of_lt_of_le_r hpos hu)
    rw [sub_eq_add_neg_r, sub_eq_add_neg_r, add_assoc_r, ← neg_add_r, ← sub_eq_add_neg_r]
    exact sub_pos_of_lt_r h2
  have hUVD : 0 < U_sq - V_sq - D_sq := by
    rw [sub_eq_add_neg_r, sub_eq_add_neg_r, add_assoc_r, ← neg_add_r, ← sub_eq_add_neg_r]
    exact sub_pos_of_lt_r hpos
  have hstep1 : U_sq - V_sq - D_sq ≤ x - y - D_sq := by
    apply add_le_add_right_r
    exact add_le_add_r hu (neg_le_neg_r hv)
  have hsq1 : (U_sq - V_sq - D_sq) * (U_sq - V_sq - D_sq) ≤ (x - y - D_sq) * (x - y - D_sq) :=
    sq_le_sq_of_nonneg_r (le_of_lt_r hUVD) hstep1
  have h4yd : ofIntR 4 * (y * D_sq) ≤ ofIntR 4 * V_sq * D_sq := by
    have h4pos : (0 : R) ≤ ofIntR 4 := ofInt_nonneg_r (by decide)
    rw [mul_assoc_r]
    exact mul_le_mul_of_nonneg_left_r h4pos (mul_le_mul_of_nonneg_right_r hd hv)
  have hdiff_pos : 0 < (x - y - D_sq) * (x - y - D_sq) - ofIntR 4 * (y * D_sq) :=
    sub_pos_of_lt_r (lt_of_le_of_lt_r h4yd (lt_of_lt_of_le_r hdisc hsq1))
  rw [← disc_identity x y D_sq] at hdiff_pos
  have hlhs_sq : ofIntR 4 * (x * y) < (x + y - D_sq) * (x + y - D_sq) :=
    lt_of_sub_pos_r hdiff_pos
  have hlhs_pos : 0 < x + y - D_sq := by
    have hny_le_y : -y ≤ y := le_trans_r (neg_le_neg_r hy0) (by rw [neg_zero_r]; exact hy0)
    have hsub : x - y - D_sq ≤ x + y - D_sq := by
      apply add_le_add_right_r
      exact add_le_add_left_r x hny_le_y
    exact lt_of_lt_of_le_r hxy_sub hsub
  have hcs : (dotR u v + dotR u v) * (dotR u v + dotR u v) ≤ ofIntR 4 * (x * y) := by
    have heq : (dotR u v + dotR u v) * (dotR u v + dotR u v) = ofIntR 4 * (dotR u v * dotR u v) := by
      rw [sq_add_r, four_mul_eq]
    rw [heq]
    have h4pos : (0 : R) ≤ ofIntR 4 := ofInt_nonneg_r (by decide)
    exact mul_le_mul_of_nonneg_left_r h4pos (cauchy_schwarz_sq u v)
  have hdot_lt : dotR u v + dotR u v < x + y - D_sq :=
    lt_of_sq_lt_sq_of_nonneg_r (le_of_lt_r hlhs_pos) (lt_of_le_of_lt_r hcs hlhs_sq)
  have hfinal := add_lt_add_left_r (sub_pos_of_lt_r hdot_lt) D_sq
  have heq_rhs : D_sq + (x + y - D_sq - (dotR u v + dotR u v)) = distSqR u v := by
    dsimp only [x, y]
    rw [← normSq_sub_expand u v]
    apply eq_of_add_neg_pair (t := D_sq + (dotR u v + dotR u v))
    simp only [sub_eq_add_neg_r, neg_add_r]
    ac_rfl
  rw [add_zero_r, heq_rhs] at hfinal
  exact hfinal

private theorem conv2_1d_ident (α β u v : R) (hsum : α + β = 1) :
    (α * (u * u) + β * (v * v)) - (α * u + β * v) * (α * u + β * v) =
    α * β * ((u - v) * (u - v)) := by
  have h1a : 1 - α = β := by rw [← hsum, add_comm_r, add_sub_cancel_r]
  have h1b : 1 - β = α := by rw [← hsum, add_sub_cancel_r]
  have hsq : (α * u + β * v) * (α * u + β * v) =
      ((α * α) * (u * u) + (β * β) * (v * v)) + ((α * β) * (u * v) + (α * β) * (u * v)) := by
    rw [sq_add_r]; ac_rfl
  have tu : α * (u * u) + -((α * α) * (u * u)) = (α * β) * (u * u) := by
    have hα : α * (1 - α) = α * β := by rw [h1a]
    rw [← hα, left_distrib_sub, mul_one_r, sub_eq_add_neg_r, right_distrib_r, neg_mul_r]
  have tv : β * (v * v) + -((β * β) * (v * v)) = (α * β) * (v * v) := by
    have hβ : β * (1 - β) = α * β := by rw [h1b, mul_comm_r]
    rw [← hβ, left_distrib_sub, mul_one_r, sub_eq_add_neg_r, right_distrib_r, neg_mul_r]
  rw [hsq, sq_sub_r, left_distrib_sub, left_distrib_r, ← tu, ← tv]
  simp only [sub_eq_add_neg_r, neg_add_r, left_distrib_r]
  ac_rfl

private theorem distSqR_conv2_le (α β : R) (a b q : R × R)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    distSqR (addR2 (smulR2 α a) (smulR2 β b)) q ≤ α * distSqR a q + β * distSqR b q := by
  have coord : ∀ u v q0 : R,
      ((α * u + β * v) - q0) * ((α * u + β * v) - q0) ≤
      α * ((u - q0) * (u - q0)) + β * ((v - q0) * (v - q0)) := by
    intro u v q0
    have hshift : (α * u + β * v) - q0 = α * (u - q0) + β * (v - q0) := by
      have hq : -((α + β) * q0) = -q0 := by rw [hsum, one_mul_r]
      rw [left_distrib_sub, left_distrib_sub, sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r,
          ← hq, right_distrib_r, neg_add_r]
      ac_rfl
    rw [hshift]
    apply le_of_sub_nonneg_r
    rw [conv2_1d_ident α β (u - q0) (v - q0) hsum]
    exact mul_nonneg_r (mul_nonneg_r hα hβ) (sq_nonneg_r ((u - q0) - (v - q0)))
  have hadd := add_le_add_r (coord a.1 b.1 q.1) (coord a.2 b.2 q.2)
  change distSqR (addR2 (smulR2 α a) (smulR2 β b)) q ≤ _
  simp only [distSqR, addR2, smulR2, left_distrib_r] at hadd ⊢
  calc
    (α * a.1 + β * b.1 - q.1) * (α * a.1 + β * b.1 - q.1) +
        (α * a.2 + β * b.2 - q.2) * (α * a.2 + β * b.2 - q.2)
        ≤ (α * ((a.1 - q.1) * (a.1 - q.1)) + β * ((b.1 - q.1) * (b.1 - q.1))) +
          (α * ((a.2 - q.2) * (a.2 - q.2)) + β * ((b.2 - q.2) * (b.2 - q.2))) := hadd
    _   = (α * ((a.1 - q.1) * (a.1 - q.1)) + α * ((a.2 - q.2) * (a.2 - q.2))) +
          (β * ((b.1 - q.1) * (b.1 - q.1)) + β * ((b.2 - q.2) * (b.2 - q.2))) := by ac_rfl

private theorem distSqR_conv2_le_bound (α β : R) (a b q : R × R) (B : R)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1)
    (ha : distSqR a q ≤ B) (hb : distSqR b q ≤ B) :
    distSqR (addR2 (smulR2 α a) (smulR2 β b)) q ≤ B := by
  have h1 := distSqR_conv2_le α β a b q hα hβ hsum
  have h2 := add_le_add_r (mul_le_mul_of_nonneg_left_r hα ha) (mul_le_mul_of_nonneg_left_r hβ hb)
  rw [← right_distrib_r, hsum, one_mul_r] at h2
  exact le_trans_r h1 h2

private theorem distSqR_unitSquare_le (v1 v2 q : R × R) (u1 u2 B : R)
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1)
    (h00 : distSqR (0, 0) q ≤ B)
    (h10 : distSqR v1 q ≤ B)
    (h01 : distSqR v2 q ≤ B)
    (h11 : distSqR (addR2 v1 v2) q ≤ B) :
    distSqR (addR2 (smulR2 u1 v1) (smulR2 u2 v2)) q ≤ B := by
  have h1u1 : 0 ≤ 1 - u1 := sub_nonneg_of_le_r hu1'
  have h1u2 : 0 ≤ 1 - u2 := sub_nonneg_of_le_r hu2'
  have hs1 : (1 - u1) + u1 = 1 := sub_add_cancel_r 1 u1
  have hs2 : (1 - u2) + u2 = 1 := sub_add_cancel_r 1 u2
  let pL := addR2 (smulR2 (1 - u2) (0, 0)) (smulR2 u2 v2)
  let pR := addR2 (smulR2 (1 - u2) v1) (smulR2 u2 (addR2 v1 v2))
  have hpL : distSqR pL q ≤ B := distSqR_conv2_le_bound (1 - u2) u2 (0, 0) v2 q B h1u2 hu2 hs2 h00 h01
  have hpR : distSqR pR q ≤ B := distSqR_conv2_le_bound (1 - u2) u2 v1 (addR2 v1 v2) q B h1u2 hu2 hs2 h10 h11
  have hcomb := distSqR_conv2_le_bound (1 - u1) u1 pL pR q B h1u1 hu1 hs1 hpL hpR
  have heq : addR2 (smulR2 (1 - u1) pL) (smulR2 u1 pR) =
      addR2 (smulR2 u1 v1) (smulR2 u2 v2) := by
    have hc : ∀ x1 x2 : R,
        (1 - u1) * ((1 - u2) * 0 + u2 * x2) + u1 * ((1 - u2) * x1 + u2 * (x1 + x2)) =
        u1 * x1 + u2 * x2 := by
      intro x1 x2
      rw [mul_zero_r, zero_add_r, left_distrib_r u2 x1 x2,
          ← add_assoc_r ((1 - u2) * x1), ← right_distrib_r (1 - u2) u2 x1, hs2, one_mul_r,
          left_distrib_r u1 x1 (u2 * x2)]
      have hl : (1 - u1) * (u2 * x2) + u1 * (u2 * x2) = u2 * x2 := by
        rw [← right_distrib_r, hs1, one_mul_r]
      calc
        (1 - u1) * (u2 * x2) + (u1 * x1 + u1 * (u2 * x2))
            = u1 * x1 + ((1 - u1) * (u2 * x2) + u1 * (u2 * x2)) := by ac_rfl
        _   = u1 * x1 + u2 * x2 := by rw [hl]
    exact Prod.ext (hc v1.1 v2.1) (hc v1.2 v2.2)
  rwa [heq] at hcomb

private theorem conv3_1d_ident (α β γ u v w : R) (hsum : α + β + γ = 1) :
    (α * (u * u) + β * (v * v) + γ * (w * w)) -
      (α * u + β * v + γ * w) * (α * u + β * v + γ * w) =
    (α * β * ((u - v) * (u - v)) + β * γ * ((v - w) * (v - w))) +
      α * γ * ((u - w) * (u - w)) := by
  have h1a : 1 - α = β + γ := by rw [← hsum, add_assoc_r, add_comm_r α, add_sub_cancel_r]
  have h1b : 1 - β = α + γ := by
    rw [← hsum, add_comm_r α β, add_assoc_r β α γ, add_comm_r β (α + γ), add_sub_cancel_r]
  have h1c : 1 - γ = α + β := by rw [← hsum, add_sub_cancel_r]
  have hsq : (α * u + β * v + γ * w) * (α * u + β * v + γ * w) =
      (((α * α) * (u * u) + (β * β) * (v * v)) + (γ * γ) * (w * w)) +
      (((α * β) * (u * v) + (α * β) * (u * v)) +
       ((β * γ) * (v * w) + (β * γ) * (v * w)) +
       ((α * γ) * (u * w) + (α * γ) * (u * w))) := by
    rw [sq_add_r (α * u + β * v) (γ * w), sq_add_r (α * u) (β * v),
        right_distrib_r (α * u) (β * v) (γ * w)]
    ac_rfl
  have tu : α * (u * u) + -((α * α) * (u * u)) = (α * β) * (u * u) + (α * γ) * (u * u) := by
    have hα : α * (1 - α) = α * β + α * γ := by rw [h1a, left_distrib_r]
    rw [← right_distrib_r, ← hα, left_distrib_sub, mul_one_r, sub_eq_add_neg_r, right_distrib_r, neg_mul_r]
  have tv : β * (v * v) + -((β * β) * (v * v)) = (α * β) * (v * v) + (β * γ) * (v * v) := by
    have hβ : β * (1 - β) = α * β + β * γ := by rw [h1b, left_distrib_r, mul_comm_r β α]
    rw [← right_distrib_r, ← hβ, left_distrib_sub, mul_one_r, sub_eq_add_neg_r, right_distrib_r, neg_mul_r]
  have tw : γ * (w * w) + -((γ * γ) * (w * w)) = (α * γ) * (w * w) + (β * γ) * (w * w) := by
    have hγ : γ * (1 - γ) = α * γ + β * γ := by rw [h1c, left_distrib_r, mul_comm_r γ α, mul_comm_r γ β]
    rw [← right_distrib_r, ← hγ, left_distrib_sub, mul_one_r, sub_eq_add_neg_r, right_distrib_r, neg_mul_r]
  have hcomb : (α * β * (u * u) + α * γ * (u * u)) +
      (α * β * (v * v) + β * γ * (v * v)) +
      (α * γ * (w * w) + β * γ * (w * w)) =
      (α * (u * u) + -((α * α) * (u * u))) +
      (β * (v * v) + -((β * β) * (v * v))) +
      (γ * (w * w) + -((γ * γ) * (w * w))) := by rw [tu, tv, tw]
  rw [hsq, sq_sub_r u v, sq_sub_r v w, sq_sub_r u w,
      left_distrib_sub (α * β), left_distrib_r (α * β),
      left_distrib_sub (β * γ), left_distrib_r (β * γ),
      left_distrib_sub (α * γ), left_distrib_r (α * γ)]
  simp only [sub_eq_add_neg_r, neg_add_r, left_distrib_r]
  calc _ = (α * (u * u) + -((α * α) * (u * u))) + (β * (v * v) + -((β * β) * (v * v))) +
            (γ * (w * w) + -((γ * γ) * (w * w))) +
            ((-(α * β * (u * v)) + -(α * β * (u * v))) +
             (-(β * γ * (v * w)) + -(β * γ * (v * w))) +
             (-(α * γ * (u * w)) + -(α * γ * (u * w)))) := by ac_rfl
    _ = _ := by rw [← hcomb]; ac_rfl

private theorem distSqR_conv3_le (α β γ : R) (a b c q : R × R)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    distSqR (addR2 (smulR2 α a) (addR2 (smulR2 β b) (smulR2 γ c))) q ≤
      α * distSqR a q + β * distSqR b q + γ * distSqR c q := by
  have coord : ∀ u v w q0 : R,
      ((α * u + (β * v + γ * w)) - q0) * ((α * u + (β * v + γ * w)) - q0) ≤
      α * ((u - q0) * (u - q0)) + β * ((v - q0) * (v - q0)) + γ * ((w - q0) * (w - q0)) := by
    intro u v w q0
    have hshift : (α * u + (β * v + γ * w)) - q0 = α * (u - q0) + β * (v - q0) + γ * (w - q0) := by
      have hq : -((α + β + γ) * q0) = -q0 := by rw [hsum, one_mul_r]
      rw [left_distrib_sub, left_distrib_sub, left_distrib_sub,
          sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r,
          ← hq, right_distrib_r, right_distrib_r, neg_add_r, neg_add_r]
      ac_rfl
    rw [hshift]
    apply le_of_sub_nonneg_r
    rw [conv3_1d_ident α β γ (u - q0) (v - q0) (w - q0) hsum]
    have t1 := mul_nonneg_r (mul_nonneg_r hα hβ) (sq_nonneg_r ((u - q0) - (v - q0)))
    have t2 := mul_nonneg_r (mul_nonneg_r hβ hγ) (sq_nonneg_r ((v - q0) - (w - q0)))
    have t3 := mul_nonneg_r (mul_nonneg_r hα hγ) (sq_nonneg_r ((u - q0) - (w - q0)))
    have t12 := add_le_add_r t1 t2
    rw [add_zero_r] at t12
    have t123 := add_le_add_r t12 t3
    rwa [add_zero_r] at t123
  have hadd := add_le_add_r (coord a.1 b.1 c.1 q.1) (coord a.2 b.2 c.2 q.2)
  change distSqR (addR2 (smulR2 α a) (addR2 (smulR2 β b) (smulR2 γ c))) q ≤ _
  simp only [distSqR, addR2, smulR2, left_distrib_r] at hadd ⊢
  calc
    (α * a.1 + (β * b.1 + γ * c.1) - q.1) * (α * a.1 + (β * b.1 + γ * c.1) - q.1) +
        (α * a.2 + (β * b.2 + γ * c.2) - q.2) * (α * a.2 + (β * b.2 + γ * c.2) - q.2)
        ≤ (α * ((a.1 - q.1) * (a.1 - q.1)) + β * ((b.1 - q.1) * (b.1 - q.1)) +
            γ * ((c.1 - q.1) * (c.1 - q.1))) +
          (α * ((a.2 - q.2) * (a.2 - q.2)) + β * ((b.2 - q.2) * (b.2 - q.2)) +
            γ * ((c.2 - q.2) * (c.2 - q.2))) := hadd
    _   = (α * ((a.1 - q.1) * (a.1 - q.1)) + α * ((a.2 - q.2) * (a.2 - q.2))) +
          (β * ((b.1 - q.1) * (b.1 - q.1)) + β * ((b.2 - q.2) * (b.2 - q.2))) +
          (γ * ((c.1 - q.1) * (c.1 - q.1)) + γ * ((c.2 - q.2) * (c.2 - q.2))) := by ac_rfl

private theorem conv3_weighted_lt {α β γ x y z B : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hx : x < B) (hy : y < B) (hz : z < B) :
    α * x + β * y + γ * z < B := by
  have max_lt : ∀ u v : R, u < B → v < B → ∃ m : R, u ≤ m ∧ v ≤ m ∧ m < B := by
    intro u v hu hv
    cases le_total_r u v with
    | inl huv => exact ⟨v, huv, le_refl_r v, hv⟩
    | inr hvu => exact ⟨u, le_refl_r u, hvu, hu⟩
  obtain ⟨m1, hxm1, hym1, hm1⟩ := max_lt x y hx hy
  obtain ⟨m, hm1m, hzm, hmB⟩ := max_lt m1 z hm1 hz
  have hxm := le_trans_r hxm1 hm1m
  have hym := le_trans_r hym1 hm1m
  have hle : α * x + β * y + γ * z ≤ m := by
    have h1 := add_le_add_r (add_le_add_r (mul_le_mul_of_nonneg_left_r hα hxm)
                                          (mul_le_mul_of_nonneg_left_r hβ hym))
                            (mul_le_mul_of_nonneg_left_r hγ hzm)
    rwa [← right_distrib_r, ← right_distrib_r, hsum, one_mul_r] at h1
  exact lt_of_le_of_lt_r hle hmB

private theorem conv3_weighted_le {α β γ x y z B : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hx : x ≤ B) (hy : y ≤ B) (hz : z ≤ B) :
    α * x + β * y + γ * z ≤ B := by
  have h1 := add_le_add_r (add_le_add_r (mul_le_mul_of_nonneg_left_r hα hx)
                                        (mul_le_mul_of_nonneg_left_r hβ hy))
                          (mul_le_mul_of_nonneg_left_r hγ hz)
  rwa [← right_distrib_r, ← right_distrib_r, hsum, one_mul_r] at h1

private theorem distSqR_conv3_pair_lt
    (α1 β1 γ1 α2 β2 γ2 : R) (a1 b1 c1 a2 b2 c2 : R × R) (B : R)
    (hα1 : 0 ≤ α1) (hβ1 : 0 ≤ β1) (hγ1 : 0 ≤ γ1) (hs1 : α1 + β1 + γ1 = 1)
    (hα2 : 0 ≤ α2) (hβ2 : 0 ≤ β2) (hγ2 : 0 ≤ γ2) (hs2 : α2 + β2 + γ2 = 1)
    (haa : distSqR a1 a2 < B) (hab : distSqR a1 b2 < B) (hac : distSqR a1 c2 < B)
    (hba : distSqR b1 a2 < B) (hbb : distSqR b1 b2 < B) (hbc : distSqR b1 c2 < B)
    (hca : distSqR c1 a2 < B) (hcb : distSqR c1 b2 < B) (hcc : distSqR c1 c2 < B) :
    distSqR (addR2 (smulR2 α1 a1) (addR2 (smulR2 β1 b1) (smulR2 γ1 c1)))
            (addR2 (smulR2 α2 a2) (addR2 (smulR2 β2 b2) (smulR2 γ2 c2))) < B := by
  let z2 := addR2 (smulR2 α2 a2) (addR2 (smulR2 β2 b2) (smulR2 γ2 c2))
  have bound1 : ∀ p : R × R, distSqR p a2 < B → distSqR p b2 < B → distSqR p c2 < B →
      distSqR p z2 < B := by
    intro p hpa hpb hpc
    rw [distSqR_comm] at hpa hpb hpc ⊢
    exact lt_of_le_of_lt_r (distSqR_conv3_le α2 β2 γ2 a2 b2 c2 p hα2 hβ2 hγ2 hs2)
      (conv3_weighted_lt hα2 hβ2 hγ2 hs2 hpa hpb hpc)
  have ha2 := bound1 a1 haa hab hac
  have hb2 := bound1 b1 hba hbb hbc
  have hc2 := bound1 c1 hca hcb hcc
  exact lt_of_le_of_lt_r (distSqR_conv3_le α1 β1 γ1 a1 b1 c1 z2 hα1 hβ1 hγ1 hs1)
    (conv3_weighted_lt hα1 hβ1 hγ1 hs1 ha2 hb2 hc2)

private theorem distSqR_conv3_pair_le
    (α1 β1 γ1 α2 β2 γ2 : R) (a1 b1 c1 a2 b2 c2 : R × R) (B : R)
    (hα1 : 0 ≤ α1) (hβ1 : 0 ≤ β1) (hγ1 : 0 ≤ γ1) (hs1 : α1 + β1 + γ1 = 1)
    (hα2 : 0 ≤ α2) (hβ2 : 0 ≤ β2) (hγ2 : 0 ≤ γ2) (hs2 : α2 + β2 + γ2 = 1)
    (haa : distSqR a1 a2 ≤ B) (hab : distSqR a1 b2 ≤ B) (hac : distSqR a1 c2 ≤ B)
    (hba : distSqR b1 a2 ≤ B) (hbb : distSqR b1 b2 ≤ B) (hbc : distSqR b1 c2 ≤ B)
    (hca : distSqR c1 a2 ≤ B) (hcb : distSqR c1 b2 ≤ B) (hcc : distSqR c1 c2 ≤ B) :
    distSqR (addR2 (smulR2 α1 a1) (addR2 (smulR2 β1 b1) (smulR2 γ1 c1)))
            (addR2 (smulR2 α2 a2) (addR2 (smulR2 β2 b2) (smulR2 γ2 c2))) ≤ B := by
  let z2 := addR2 (smulR2 α2 a2) (addR2 (smulR2 β2 b2) (smulR2 γ2 c2))
  have bound1 : ∀ p : R × R, distSqR p a2 ≤ B → distSqR p b2 ≤ B → distSqR p c2 ≤ B →
      distSqR p z2 ≤ B := by
    intro p hpa hpb hpc
    rw [distSqR_comm] at hpa hpb hpc ⊢
    exact le_trans_r (distSqR_conv3_le α2 β2 γ2 a2 b2 c2 p hα2 hβ2 hγ2 hs2)
      (conv3_weighted_le hα2 hβ2 hγ2 hs2 hpa hpb hpc)
  have ha2 := bound1 a1 haa hab hac
  have hb2 := bound1 b1 hba hbb hbc
  have hc2 := bound1 c1 hca hcb hcc
  exact le_trans_r (distSqR_conv3_le α1 β1 γ1 a1 b1 c1 z2 hα1 hβ1 hγ1 hs1)
    (conv3_weighted_le hα1 hβ1 hγ1 hs1 ha2 hb2 hc2)

/-- Gram matrix lower bound: if `g00 > lam` and `g01^2 ≤ (g00 - lam)(g11 - lam)`,
    then `lam * (t1^2 + t2^2) ≤ ||t1 v1 + t2 v2||^2`. -/
theorem gram_quad_ge (v1 v2 : R × R) (lam t1 t2 : R)
    (h00 : lam < normSqR v1)
    (hdet : dotR v1 v2 * dotR v1 v2 ≤ (normSqR v1 - lam) * (normSqR v2 - lam)) :
    lam * (t1 * t1 + t2 * t2) ≤ normSqR (addR2 (smulR2 t1 v1) (smulR2 t2 v2)) := by
  let g00 := normSqR v1
  let g01 := dotR v1 v2
  let g11 := normSqR v2
  let a := g00 - lam
  let c := g11 - lam
  have ha_pos : 0 < a := sub_pos_of_lt_r h00
  have hexpand : normSqR (addR2 (smulR2 t1 v1) (smulR2 t2 v2)) - lam * (t1 * t1 + t2 * t2) =
      a * (t1 * t1) + (g01 * t1 * t2 + g01 * t1 * t2) + c * (t2 * t2) := by
    have hnorm : normSqR (addR2 (smulR2 t1 v1) (smulR2 t2 v2)) =
        g00 * (t1 * t1) + (g01 * t1 * t2 + g01 * t1 * t2) + g11 * (t2 * t2) := by
      simp only [normSqR, addR2, smulR2, g00, g01, g11, dotR]
      rw [sq_add_r (t1 * v1.1) (t2 * v2.1), sq_add_r (t1 * v1.2) (t2 * v2.2),
          right_distrib_r (v1.1 * v1.1) (v1.2 * v1.2) (t1 * t1),
          right_distrib_r (v2.1 * v2.1) (v2.2 * v2.2) (t2 * t2),
          right_distrib_r (v1.1 * v2.1) (v1.2 * v2.2) t1,
          right_distrib_r (v1.1 * v2.1 * t1) (v1.2 * v2.2 * t1) t2]
      ac_rfl
    rw [hnorm, left_distrib_r lam (t1 * t1) (t2 * t2), sub_add_eq_sub_sub_r]
    change (g00 * (t1 * t1) + (g01 * t1 * t2 + g01 * t1 * t2) + g11 * (t2 * t2)) -
        lam * (t1 * t1) - lam * (t2 * t2) =
      (g00 - lam) * (t1 * t1) + (g01 * t1 * t2 + g01 * t1 * t2) + (g11 - lam) * (t2 * t2)
    rw [right_distrib_sub g00 lam (t1 * t1), right_distrib_sub g11 lam (t2 * t2),
        sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r]
    ac_rfl
  have hcomplete : a * (a * (t1 * t1) + (g01 * t1 * t2 + g01 * t1 * t2) + c * (t2 * t2)) =
      (a * t1 + g01 * t2) * (a * t1 + g01 * t2) + (a * c - g01 * g01) * (t2 * t2) := by
    rw [sq_add_r (a * t1) (g01 * t2), left_distrib_r a, left_distrib_r a, left_distrib_r a,
        right_distrib_sub (a * c) (g01 * g01) (t2 * t2), sub_eq_add_neg_r]
    symm
    apply eq_of_add_neg_pair (t := g01 * g01 * (t2 * t2))
    ac_rfl
  have hnonneg : 0 ≤ (a * t1 + g01 * t2) * (a * t1 + g01 * t2) + (a * c - g01 * g01) * (t2 * t2) := by
    have h1 := sq_nonneg_r (a * t1 + g01 * t2)
    have h2 := mul_nonneg_r (sub_nonneg_of_le_r hdet) (sq_nonneg_r t2)
    have h := add_le_add_r h1 h2
    rwa [add_zero_r] at h
  rw [← hcomplete] at hnonneg
  have hmul := mul_le_mul_of_nonneg_left_r (le_of_lt_r (inv_pos_r ha_pos)) hnonneg
  rw [mul_zero_r, ← mul_assoc_r, mul_inv_cancel_left_r (ne_of_gt_r ha_pos), one_mul_r,
      ← hexpand] at hmul
  exact le_of_sub_nonneg_r hmul

end Geom2D

/-! ## Sector Triangulation & Polygon Containment -/

section SectorTriangulation

variable {R : Type u} [ArchOrderedField R]

private theorem list_sum_pos {xs : List R} (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 0 < x) :
    0 < xs.foldl (· + ·) 0 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.foldl, zero_add_r]
    clear hne
    induction t generalizing a with
    | nil => exact hpos a (by simp)
    | cons b t' ih =>
      simp only [List.foldl]
      have ha : 0 < a := hpos a (by simp)
      have hpos' : ∀ x ∈ (a + b) :: t', 0 < x := by
        intro x hx
        simp only [List.mem_cons] at hx
        cases hx with
        | inl heq =>
          rw [heq]
          have hb : 0 < b := hpos b (by simp)
          have := add_lt_add_left_r hb a
          rw [add_zero_r] at this
          exact lt_trans_r ha this
        | inr hmem => exact hpos x (by simp [hmem])
      exact ih (a + b) hpos'

private theorem foldl_det2_sum (us : List (R × R)) (w : R × R) :
    (us.map (fun u => det2R u w)).foldl (· + ·) 0 =
    det2R (us.foldl addR2 (0, 0)) w := by
  suffices ∀ acc : R × R,
      (us.map (fun u => det2R u w)).foldl (· + ·) (det2R acc w) =
      det2R (us.foldl addR2 acc) w by
    have h := this (0, 0)
    have hz : det2R (0, 0) w = 0 := by
      simp [det2R, zero_mul_r, sub_self_r]
    rwa [hz] at h
  induction us with
  | nil => intro acc; rfl
  | cons u t ih =>
    intro acc
    simp only [List.map, List.foldl]
    have hlin : det2R acc w + det2R u w = det2R (addR2 acc u) w := by
      simp only [det2R, addR2, right_distrib_r, sub_eq_add_neg_r, neg_add_r]; ac_rfl
    rw [hlin]
    exact ih (addR2 acc u)

private theorem exists_sign_transition (f : Nat → R) (m : Nat) (hm : 0 < m)
    (t1 : Nat) (ht1 : t1 < m) (hf1 : 0 ≤ f t1)
    (t2 : Nat) (ht2 : t2 < m) (hf2 : f t2 ≤ 0) :
    ∃ t < m, 0 ≤ f t ∧ f ((t + 1) % m) ≤ 0 := by
  let k0 := (t2 + m - t1) % m
  have hk0_mod : (t1 + k0) % m = t2 := by
    have hsum : t1 + (t2 + m - t1) = t2 + m := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ht2
  have hstep : ∀ k cur : Nat, cur < m → 0 ≤ f cur → f ((cur + (k + 1)) % m) ≤ 0 →
      ∃ t < m, 0 ≤ f t ∧ f ((t + 1) % m) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      intro cur hcur hge hle
      exact ⟨cur, hcur, hge, hle⟩
    | succ k' ih =>
      intro cur hcur hge hle
      let nxt := (cur + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ hm
      cases le_total_r (f nxt) 0 with
      | inl hle_nxt => exact ⟨cur, hcur, hge, hle_nxt⟩
      | inr hge_nxt =>
        have heq : (nxt + (k' + 1)) % m = (cur + (k' + 2)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [← heq] at hle
        exact ih nxt hnxt hge_nxt hle
  by_cases hkz : k0 = 0
  · have hm1 : m = (m - 1) + 1 := by omega
    have hf2' : f ((t1 + ((m - 1) + 1)) % m) ≤ 0 := by
      rw [← hm1, Nat.add_mod_right, Nat.mod_eq_of_lt ht1]
      rw [hkz, Nat.add_zero, Nat.mod_eq_of_lt ht1] at hk0_mod
      rwa [hk0_mod]
    exact hstep (m - 1) t1 ht1 hf1 hf2'
  · have hk1 : k0 = (k0 - 1) + 1 := by omega
    rw [hk1] at hk0_mod
    have hf2' : f ((t1 + ((k0 - 1) + 1)) % m) ≤ 0 := by rwa [hk0_mod]
    exact hstep (k0 - 1) t1 ht1 hf1 hf2'

private theorem list_sum_zero_exists_ge_le (us : List (R × R)) (hne : us ≠ [])
    (hsum : us.foldl addR2 (0, 0) = (0, 0)) (w : R × R) :
    (∃ i, ∃ hi : i < us.length, 0 ≤ det2R (us[i]'hi) w) ∧
    (∃ j, ∃ hj : j < us.length, det2R (us[j]'hj) w ≤ 0) := by
  have hsum_det : (us.map (fun u => det2R u w)).foldl (· + ·) 0 = 0 := by
    rw [foldl_det2_sum, hsum]
    simp [det2R, zero_mul_r, sub_self_r]
  constructor
  · by_cases h : ∃ i, ∃ hi : i < us.length, 0 ≤ det2R (us[i]'hi) w
    · exact h
    · exfalso
      have hfold_neg : (us.map (fun u => -det2R u w)).foldl (· + ·) 0 =
          -((us.map (fun u => det2R u w)).foldl (· + ·) 0) := by
        clear hne hsum_det hsum h
        suffices ∀ acc : R,
            (us.map (fun u => -det2R u w)).foldl (· + ·) (-acc) =
            -((us.map (fun u => det2R u w)).foldl (· + ·) acc) by
          have := this 0
          rwa [neg_zero_r] at this
        induction us with
        | nil => intro acc; rfl
        | cons u t ih =>
          intro acc
          simp only [List.map, List.foldl]
          rw [← neg_add_r]
          exact ih (acc + det2R u w)
      have hneg : ∀ x ∈ (us.map (fun u => det2R u w)), 0 < -x := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hu
        have hnot : ¬ 0 ≤ det2R (us[i]'hi) w := fun hle => h ⟨i, hi, hle⟩
        have hlt : det2R (us[i]'hi) w < 0 := by
          cases lt_or_ge_r (det2R (us[i]'hi) w) 0 with
          | inl hlt => exact hlt
          | inr hge => exact absurd hge hnot
        rw [← heq]
        have := neg_lt_neg_r_aux hlt
        rwa [neg_zero_r] at this
      have hmap_neg_ne : (us.map (fun u => -det2R u w)) ≠ [] := by
        cases us with | nil => exact absurd rfl hne | cons _ _ => simp
      have hpos_sum : 0 < (us.map (fun u => -det2R u w)).foldl (· + ·) 0 := by
        apply list_sum_pos hmap_neg_ne
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        exact hneg (det2R u w) (List.mem_map.mpr ⟨u, hu, rfl⟩)
      rw [hfold_neg, hsum_det, neg_zero_r] at hpos_sum
      exact lt_irrefl_r (0 : R) hpos_sum
  · by_cases h : ∃ j, ∃ hj : j < us.length, det2R (us[j]'hj) w ≤ 0
    · exact h
    · exfalso
      have hpos : ∀ x ∈ (us.map (fun u => det2R u w)), 0 < x := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hu
        have hnot : ¬ det2R (us[j]'hj) w ≤ 0 := fun hle => h ⟨j, hj, hle⟩
        rw [← heq]
        cases lt_or_ge_r 0 (det2R (us[j]'hj) w) with
        | inl hlt => exact hlt
        | inr hle => exact absurd hle hnot
      have hmap_ne : us.map (fun u => det2R u w) ≠ [] := by
        cases us with | nil => exact absurd rfl hne | cons _ _ => simp
      have hpos_sum : 0 < (us.map (fun u => det2R u w)).foldl (· + ·) 0 :=
        list_sum_pos hmap_ne hpos
      rw [hsum_det] at hpos_sum
      exact lt_irrefl_r (0 : R) hpos_sum
where
  neg_lt_neg_r_aux {a b : R} (hab : a < b) : -b < -a := by
    apply lt_of_sub_pos_r
    rw [sub_eq_add_neg_r, neg_neg_r, add_comm_r, ← sub_eq_add_neg_r]
    exact sub_pos_of_lt_r hab

private theorem cramer_2d (u1 u2 w : R × R) :
    let d := det2R u1 u2
    let b := det2R w u2
    let g := det2R u1 w
    addR2 (smulR2 b u1) (smulR2 g u2) = smulR2 d w := by
  intro d b g
  have h1 : (w.1 * u2.2 - w.2 * u2.1) * u1.1 + (u1.1 * w.2 - u1.2 * w.1) * u2.1 =
      (u1.1 * u2.2 - u1.2 * u2.1) * w.1 := by
    rw [right_distrib_sub, right_distrib_sub, right_distrib_sub]
    simp only [sub_eq_add_neg_r]
    have hmid : -(w.2 * u2.1 * u1.1) + u1.1 * w.2 * u2.1 = 0 := by
      have heq : u1.1 * w.2 * u2.1 = w.2 * u2.1 * u1.1 := by ac_rfl
      rw [heq, neg_add_self_r]
    calc
      w.1 * u2.2 * u1.1 + -(w.2 * u2.1 * u1.1) + (u1.1 * w.2 * u2.1 + -(u1.2 * w.1 * u2.1))
          = (w.1 * u2.2 * u1.1 + -(u1.2 * w.1 * u2.1)) +
            (-(w.2 * u2.1 * u1.1) + u1.1 * w.2 * u2.1) := by ac_rfl
      _   = u1.1 * u2.2 * w.1 + -(u1.2 * u2.1 * w.1) := by
            rw [hmid, add_zero_r]; ac_rfl
  have h2 : (w.1 * u2.2 - w.2 * u2.1) * u1.2 + (u1.1 * w.2 - u1.2 * w.1) * u2.2 =
      (u1.1 * u2.2 - u1.2 * u2.1) * w.2 := by
    rw [right_distrib_sub, right_distrib_sub, right_distrib_sub]
    simp only [sub_eq_add_neg_r]
    have hmid : w.1 * u2.2 * u1.2 + -(u1.2 * w.1 * u2.2) = 0 := by
      have heq : u1.2 * w.1 * u2.2 = w.1 * u2.2 * u1.2 := by ac_rfl
      rw [heq, add_neg_r]
    calc
      w.1 * u2.2 * u1.2 + -(w.2 * u2.1 * u1.2) + (u1.1 * w.2 * u2.2 + -(u1.2 * w.1 * u2.2))
          = (u1.1 * w.2 * u2.2 + -(w.2 * u2.1 * u1.2)) +
            (w.1 * u2.2 * u1.2 + -(u1.2 * w.1 * u2.2)) := by ac_rfl
      _   = u1.1 * u2.2 * w.2 + -(u1.2 * u2.1 * w.2) := by
            rw [hmid, add_zero_r]; ac_rfl
  exact Prod.ext h1 h2

private theorem orient_eq_det_diff (o v1 v2 z : R × R) :
    orientR v1 v2 z =
    det2R (subR2 v1 o) (subR2 v2 o) - det2R (subR2 z o) (subR2 v2 o) - det2R (subR2 v1 o) (subR2 z o) := by
  simp only [orientR, det2R, subR2]
  have hd : ∀ a b c : R, a - b = (a - c) - (b - c) := by
    intro a b c
    rw [sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r, sub_eq_add_neg_r, neg_add_r, neg_neg_r]
    symm
    apply eq_of_add_neg_pair (t := c)
    ac_rfl
  rw [hd v2.1 v1.1 o.1, hd z.2 v1.2 o.2, hd v2.2 v1.2 o.2, hd z.1 v1.1 o.1]
  let x1 := v1.1 - o.1; let y1 := v1.2 - o.2
  let x2 := v2.1 - o.1; let y2 := v2.2 - o.2
  let x3 := z.1 - o.1;  let y3 := z.2 - o.2
  change (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) =
      (x1 * y2 - y1 * x2) - (x3 * y2 - y3 * x2) - (x1 * y3 - y1 * x3)
  apply eq_of_add_neg_pair (t := x1 * y1)
  simp only [sub_eq_add_neg_r, left_distrib_r, right_distrib_r, neg_add_r, mul_neg_r, neg_mul_r, neg_neg_r]
  ac_rfl

/-- Sector triangulation theorem: every `z` satisfying all edge half-planes of a star-shaped
    CCW polygon `(o, vs)` falls in some triangle `Δ(o, vs[t], vs[(t+1)%m])` with explicit
    non-negative barycentric coordinates summing to 1. -/
theorem polygon_containment_barycentric (o : R × R) (vs : List (R × R)) (z : R × R)
    (hm : 0 < vs.length)
    (hcentroid : (vs.map (fun v => subR2 v o)).foldl addR2 (0, 0) = (0, 0))
    (hccw : ∀ t (ht : t < vs.length),
      0 < det2R (subR2 (vs[t]'ht) o) (subR2 (vs[(t + 1) % vs.length]'(Nat.mod_lt _ hm)) o))
    (hedges : ∀ t (ht : t < vs.length),
      0 ≤ orientR (vs[t]'ht) (vs[(t + 1) % vs.length]'(Nat.mod_lt _ hm)) z) :
    ∃ t, ∃ ht : t < vs.length, ∃ α β γ : R,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      z = addR2 (smulR2 α o)
            (addR2 (smulR2 β (vs[t]'ht)) (smulR2 γ (vs[(t + 1) % vs.length]'(Nat.mod_lt _ hm)))) := by
  let m := vs.length
  let us := vs.map (fun v => subR2 v o)
  have hus_len : us.length = m := by simp [us, m]
  have hus_ne : us ≠ [] := by
    intro hnil
    rw [hnil] at hus_len
    simp at hus_len
    omega
  let w := subR2 z o
  have hge_le := list_sum_zero_exists_ge_le us hus_ne hcentroid w
  obtain ⟨⟨t1, ht1', hf1'⟩, ⟨t2, ht2', hf2'⟩⟩ := hge_le
  have ht1 : t1 < m := by omega
  have ht2 : t2 < m := by omega
  let f : Nat → R := fun t => if h : t < m then det2R (subR2 (vs[t]'h) o) w else 0
  have hf1 : 0 ≤ f t1 := by
    simp only [f, dif_pos ht1]
    rwa [List.getElem_map] at hf1'
  have hf2 : f t2 ≤ 0 := by
    simp only [f, dif_pos ht2]
    rwa [List.getElem_map] at hf2'
  obtain ⟨t, ht, hft, hfnxt⟩ := exists_sign_transition f m hm t1 ht1 hf1 t2 ht2 hf2
  have hnxt : (t + 1) % m < m := Nat.mod_lt _ hm
  have ha_nonneg : 0 ≤ det2R (subR2 (vs[t]'ht) o) w := by
    simpa [f, ht] using hft
  have hnxt_nonpos : det2R (subR2 (vs[(t + 1) % m]'hnxt) o) w ≤ 0 := by
    simpa [f, hnxt] using hfnxt
  have hb_nonneg : 0 ≤ det2R w (subR2 (vs[(t + 1) % m]'hnxt) o) := by
    have hskew : det2R w (subR2 (vs[(t + 1) % m]'hnxt) o) =
        -(det2R (subR2 (vs[(t + 1) % m]'hnxt) o) w) := by
      simp [det2R, neg_sub_r, mul_comm_r]
    rw [hskew]
    exact neg_nonneg_of_nonpos_r hnxt_nonpos
  let u1 := subR2 (vs[t]'ht) o
  let u2 := subR2 (vs[(t + 1) % m]'hnxt) o
  let d := det2R u1 u2
  have hd_pos : 0 < d := hccw t ht
  have hd_inv_pos : 0 < invR d := inv_pos_r hd_pos
  let b := det2R w u2
  let a := det2R u1 w
  let β := b * invR d
  let γ := a * invR d
  let α := 1 - β - γ
  refine ⟨t, ht, α, β, γ, ?_, ?_, ?_, ?_, ?_⟩
  · have horient : 0 ≤ orientR (vs[t]'ht) (vs[(t + 1) % m]'hnxt) z := hedges t ht
    rw [orient_eq_det_diff o] at horient
    have hdα : d * α = d - b - a := by
      change d * (1 - b * invR d - a * invR d) = d - b - a
      rw [left_distrib_sub, left_distrib_sub, mul_one_r,
          mul_comm_r d (b * invR d), mul_assoc_r, mul_inv_cancel_left_r (ne_of_gt_r hd_pos), mul_one_r,
          mul_comm_r d (a * invR d), mul_assoc_r, mul_inv_cancel_left_r (ne_of_gt_r hd_pos), mul_one_r]
    have hmul := mul_nonneg_r (le_of_lt_r hd_inv_pos) (by rwa [← hdα] at horient)
    rw [← mul_assoc_r, mul_inv_cancel_left_r (ne_of_gt_r hd_pos), one_mul_r] at hmul
    exact hmul
  · exact mul_nonneg_r hb_nonneg (le_of_lt_r hd_inv_pos)
  · exact mul_nonneg_r ha_nonneg (le_of_lt_r hd_inv_pos)
  · change (1 - β - γ) + β + γ = 1
    rw [sub_add_comm_r (1 - β) γ β, sub_add_cancel_r, sub_add_cancel_r]
  · have hcram := cramer_2d u1 u2 w
    have hw_eq : w = addR2 (smulR2 β u1) (smulR2 γ u2) := by
      have hscaled := congrArg (smulR2 (invR d)) hcram
      have hleft : smulR2 (invR d) (addR2 (smulR2 b u1) (smulR2 a u2)) =
          addR2 (smulR2 β u1) (smulR2 γ u2) := by
        simp only [smulR2, addR2]
        apply Prod.ext <;>
        · dsimp
          rw [left_distrib_r]
          change invR d * (b * _) + invR d * (a * _) = (b * invR d) * _ + (a * invR d) * _
          ac_rfl
      have hright : smulR2 (invR d) (smulR2 d w) = w := by
        simp only [smulR2]
        apply Prod.ext <;>
        · dsimp; rw [← mul_assoc_r, mul_inv_cancel_left_r (ne_of_gt_r hd_pos), one_mul_r]
      rw [hleft, hright] at hscaled
      exact hscaled.symm
    have hcoord : ∀ zc oc v1c v2c : R,
        zc - oc = β * (v1c - oc) + γ * (v2c - oc) →
        zc = (1 - β - γ) * oc + (β * v1c + γ * v2c) := by
      intro zc oc v1c v2c hz
      have h1 := congrArg (· + oc) hz
      dsimp at h1
      rw [sub_add_cancel_r] at h1
      rw [h1, left_distrib_sub β v1c oc, left_distrib_sub γ v2c oc,
          right_distrib_sub (1 - β) γ oc, right_distrib_sub 1 β oc, one_mul_r]
      simp only [sub_eq_add_neg_r]
      ac_rfl
    exact Prod.ext
      (hcoord z.1 o.1 (vs[t]'ht).1 (vs[(t + 1) % m]'hnxt).1 (congrArg Prod.fst hw_eq))
      (hcoord z.2 o.2 (vs[t]'ht).2 (vs[(t + 1) % m]'hnxt).2 (congrArg Prod.snd hw_eq))

end SectorTriangulation

/-! ## Periodic Power-Diagram Certificate, Definition, Checker, and Main Theorem -/

/-- 2×2 rational matrix represented by its two columns `c1`, `c2`. -/
structure Mat2Q where
  c1 : Q2
  c2 : Q2
  deriving Repr, BEq, DecidableEq

namespace Mat2Q

def posDen (A : Mat2Q) : Bool := Q2.posDen A.c1 && Q2.posDen A.c2

def det (A : Mat2Q) : Q := Q2.det2 A.c1 A.c2

def inv (A : Mat2Q) : Mat2Q :=
  let d := A.det
  ⟨⟨Q.div A.c2.y d, Q.div (Q.neg A.c1.y) d⟩,
   ⟨Q.div (Q.neg A.c2.x) d, Q.div A.c1.x d⟩⟩

def mulQ2 (A : Mat2Q) (u : Q2) : Q2 :=
  Q2.add (Q2.smul u.x A.c1) (Q2.smul u.y A.c2)

def mulR {R : Type u} [ArchOrderedField R] (A : Mat2Q) (u : R × R) : R × R :=
  addR2 (smulR2 u.1 (evalQ2 A.c1)) (smulR2 u.2 (evalQ2 A.c2))

private theorem evalQ2_mulQ2 {R : Type u} [ArchOrderedField R] {A : Mat2Q} {u : Q2}
    (hA : posDen A = true) (hu : Q2.posDen u = true) :
    evalQ2 (R := R) (A.mulQ2 u) = A.mulR (evalQ2 u) := by
  simp only [posDen, Q2.posDen, Bool.and_eq_true] at hA hu
  have h1 : Q2.posDen (Q2.smul u.x A.c1) = true :=
    posDen_Q2_smul hu.1 (by simp [Q2.posDen, hA.1])
  have h2 : Q2.posDen (Q2.smul u.y A.c2) = true :=
    posDen_Q2_smul hu.2 (by simp [Q2.posDen, hA.2])
  rw [mulQ2, evalQ2_add h1 h2,
      evalQ2_smul hu.1 (by simp [Q2.posDen, hA.1]),
      evalQ2_smul hu.2 (by simp [Q2.posDen, hA.2])]
  rfl

private theorem mulR_sub {R : Type u} [ArchOrderedField R] (A : Mat2Q) (u v : R × R) :
    A.mulR (subR2 u v) = subR2 (A.mulR u) (A.mulR v) := by
  simp only [mulR, subR2, addR2, smulR2]
  apply Prod.ext <;>
  · simp only [sub_eq_add_neg_r, right_distrib_r, neg_add_r, neg_mul_r]; ac_rfl

private theorem mulR_add {R : Type u} [ArchOrderedField R] (A : Mat2Q) (u v : R × R) :
    A.mulR (addR2 u v) = addR2 (A.mulR u) (A.mulR v) := by
  simp only [mulR, addR2, smulR2]
  apply Prod.ext <;>
  · dsimp; rw [right_distrib_r, right_distrib_r]; ac_rfl

private theorem mulR_mulInv {R : Type u} [ArchOrderedField R] (A : Mat2Q)
    (hA : posDen A = true) (hdet : A.det.num ≠ 0) (x : R × R) :
    A.mulR (A.inv.mulR x) = x := by
  simp only [posDen, Q2.posDen, Bool.and_eq_true, posDen_iff] at hA
  let d := A.det
  have hd_pos : 0 < d.den :=
    den_pos_sub (den_pos_mul hA.1.1 hA.2.2) (den_pos_mul hA.1.2 hA.2.1)
  have hd_eval : evalQ (R := R) d =
      evalQ A.c1.x * evalQ A.c2.y - evalQ A.c1.y * evalQ A.c2.x := by
    change evalQ (Q2.det2 A.c1 A.c2) = _
    rw [evalQ_det2 (by simp [Q2.posDen, posDen_iff, hA.1]) (by simp [Q2.posDen, posDen_iff, hA.2])]
    rfl
  have hd_ne : evalQ (R := R) d ≠ 0 := by
    intro heq
    have hmul := mul_den_evalQ (R := R) hd_pos
    rw [heq, mul_zero_r] at hmul
    cases Int.lt_or_gt_of_ne hdet with
    | inl hlt =>
      have := ofInt_lt_r (R := R) hlt
      rw [ofInt_zero_r, ← hmul] at this
      exact lt_irrefl_r (0 : R) this
    | inr hgt =>
      have := ofInt_lt_r (R := R) hgt
      rw [ofInt_zero_r, ← hmul] at this
      exact lt_irrefl_r (0 : R) this
  let c11 := evalQ (R := R) A.c1.x
  let c21 := evalQ (R := R) A.c1.y
  let c12 := evalQ (R := R) A.c2.x
  let c22 := evalQ (R := R) A.c2.y
  let id := invR (evalQ (R := R) d)
  have hi11 : evalQ (R := R) A.inv.c1.x = c22 * id := evalQ_div hA.2.2 hd_pos hdet
  have hi21 : evalQ (R := R) A.inv.c1.y = (-c21) * id := by
    change evalQ (Q.div A.c1.y.neg A.det) = _
    rw [evalQ_div (den_pos_neg hA.1.2) hd_pos hdet, evalQ_neg]
  have hi12 : evalQ (R := R) A.inv.c2.x = (-c12) * id := by
    change evalQ (Q.div A.c2.x.neg A.det) = _
    rw [evalQ_div (den_pos_neg hA.2.1) hd_pos hdet, evalQ_neg]
  have hi22 : evalQ (R := R) A.inv.c2.y = c11 * id := evalQ_div hA.1.1 hd_pos hdet
  simp only [mulR, addR2, smulR2, evalQ2]
  rw [hi11, hi21, hi12, hi22]
  have hc1 :
      (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c11 +
      (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c12 = x.1 := by
    have hfact :
        (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c11 +
        (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c12 =
        id * ((c11 * c22 - c21 * c12) * x.1) := by
      simp only [sub_eq_add_neg_r, left_distrib_r, right_distrib_r, neg_add_r, mul_neg_r, neg_mul_r]
      have hcancel : -(x.2 * (c12 * id) * c11) + x.2 * (c11 * id) * c12 = 0 := by
        have heq : x.2 * (c11 * id) * c12 = x.2 * (c12 * id) * c11 := by ac_rfl
        rw [heq, neg_add_self_r]
      calc
        x.1 * (c22 * id) * c11 + -(x.2 * (c12 * id) * c11) +
            (-(x.1 * (c21 * id) * c12) + x.2 * (c11 * id) * c12)
            = (x.1 * (c22 * id) * c11 + -(x.1 * (c21 * id) * c12)) +
              (-(x.2 * (c12 * id) * c11) + x.2 * (c11 * id) * c12) := by ac_rfl
        _   = id * (c11 * c22 * x.1) + -(id * (c21 * c12 * x.1)) := by
              rw [hcancel, add_zero_r]; ac_rfl
    rw [hfact, ← hd_eval, ← mul_assoc_r, mul_inv_cancel_left_r hd_ne, one_mul_r]
  have hc2 :
      (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c21 +
      (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c22 = x.2 := by
    have hfact :
        (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c21 +
        (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c22 =
        id * ((c11 * c22 - c21 * c12) * x.2) := by
      simp only [sub_eq_add_neg_r, left_distrib_r, right_distrib_r, neg_add_r, mul_neg_r, neg_mul_r]
      have hcancel : x.1 * (c22 * id) * c21 + -(x.1 * (c21 * id) * c22) = 0 := by
        have heq : x.1 * (c22 * id) * c21 = x.1 * (c21 * id) * c22 := by ac_rfl
        rw [heq, add_neg_r]
      calc
        x.1 * (c22 * id) * c21 + -(x.2 * (c12 * id) * c21) +
            (-(x.1 * (c21 * id) * c22) + x.2 * (c11 * id) * c22)
            = (x.2 * (c11 * id) * c22 + -(x.2 * (c12 * id) * c21)) +
              (x.1 * (c22 * id) * c21 + -(x.1 * (c21 * id) * c22)) := by ac_rfl
        _   = id * (c11 * c22 * x.2) + -(id * (c21 * c12 * x.2)) := by
              rw [hcancel, add_zero_r]; ac_rfl
    rw [hfact, ← hd_eval, ← mul_assoc_r, mul_inv_cancel_left_r hd_ne, one_mul_r]
  exact Prod.ext hc1 hc2

end Mat2Q

structure SiteCert where
  p : Q2
  w : Q
  color : Nat
  deriving Repr, BEq, DecidableEq

structure EdgeCert where
  v : Q2
  farkas : List ((Nat × Int × Int) × Q)
  deriving Repr, BEq, DecidableEq

structure CellCert where
  origin : Q2
  edges : Array EdgeCert
  deriving Repr, BEq, DecidableEq

structure SepCert where
  i : Nat
  j : Nat
  t1 : Int
  t2 : Int
  n : Q2
  lVal : Q
  uVal : Q
  farkasI : List (Nat × Q)
  farkasJ : List (Nat × Q)
  deriving Repr, BEq, DecidableEq

structure PeriodicCert where
  k : Nat
  dSqByColor : Array Q
  bSpanSqByColor : Array Q
  matA : Mat2Q
  sites : Array SiteCert
  rNbr : Nat
  rInner : Nat
  rBox : Nat
  rGap : Nat
  lambdaMin : Q
  bCornerSq : Q
  c0Bound : Q
  dInnerSq : Q
  cells : Array CellCert
  seps : List SepCert
  deriving Repr, BEq, DecidableEq

def dSqOf (cert : PeriodicCert) [NeZero cert.k] (c : Fin cert.k) : Q :=
  cert.dSqByColor.getD c.1 Q.zero

/-! ### Total Periodic Power-Diagram Coloring `powerColoring` -/

def reduceToFund {R : Type u} [ArchOrderedField R] (cert : PeriodicCert) (x : R × R) : R × R :=
  let u := cert.matA.inv.mulR x
  let n1 := floorR u.1
  let n2 := floorR u.2
  subR2 x (cert.matA.mulR (ofIntR n1, ofIntR n2))

def candCenter {R : Type u} [ArchOrderedField R] (cert : PeriodicCert)
    (c : Nat × Int × Int) : R × R :=
  let s := cert.sites.getD c.1 ⟨Q2.zero, Q.zero, 0⟩
  addR2 (evalQ2 s.p) (cert.matA.mulR (ofIntR c.2.1, ofIntR c.2.2))

def candPowDist {R : Type u} [ArchOrderedField R] (cert : PeriodicCert)
    (x0 : R × R) (c : Nat × Int × Int) : R :=
  let s := cert.sites.getD c.1 ⟨Q2.zero, Q.zero, 0⟩
  distSqR x0 (candCenter cert c) - evalQ s.w

def candList (M rBox : Nat) : List (Nat × Int × Int) :=
  (List.range M).flatMap fun (i : Nat) =>
    (List.range (2 * rBox + 1)).flatMap fun (a : Nat) =>
      (List.range (2 * rBox + 1)).map fun (b : Nat) =>
        (i, (a : Int) - (rBox : Int), (b : Int) - (rBox : Int))

noncomputable def argminCand {R : Type u} [ArchOrderedField R]
    (cert : PeriodicCert) (x0 : R × R) :
    (Nat × Int × Int) → List (Nat × Int × Int) → (Nat × Int × Int)
  | best, [] => best
  | best, c :: cs =>
    open Classical in
    if candPowDist cert x0 c < candPowDist cert x0 best then
      argminCand cert x0 c cs
    else
      argminCand cert x0 best cs

noncomputable def winnerCand {R : Type u} [ArchOrderedField R]
    (cert : PeriodicCert) (x0 : R × R) : Nat × Int × Int :=
  match candList cert.sites.size cert.rBox with
  | [] => (0, 0, 0)
  | c :: cs => argminCand cert x0 c cs

/-- Total periodic Power-Diagram coloring of `R × R` with `cert.k` colors. -/
noncomputable def powerColoring {R : Type u} [ArchOrderedField R]
    (cert : PeriodicCert) [NeZero cert.k] (x : R × R) : Fin cert.k :=
  let x0 := reduceToFund cert x
  let w := winnerCand cert x0
  let cNat := (cert.sites.getD w.1 ⟨Q2.zero, Q.zero, 0⟩).color
  ⟨cNat % cert.k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne cert.k))⟩

/-! ### Certificate Checker `verifyPeriodicCert` -/

def bisectorHP (cert : PeriodicCert) (i : Nat) (cand : Nat × Int × Int) : Q2 × Q :=
  let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
  let sj := cert.sites.getD cand.1 ⟨Q2.zero, Q.zero, 0⟩
  let pj := Q2.add sj.p (cert.matA.mulQ2 (Q2.ofInt cand.2.1 cand.2.2))
  let a := Q2.smul (Q.ofInt 2) (Q2.sub pj si.p)
  let rhs := Q.sub (Q.sub (Q2.normSq pj) sj.w) (Q.sub (Q2.normSq si.p) si.w)
  (a, rhs)

def edgeHP (cell : CellCert) (t : Nat) : Q2 × Q :=
  let m := cell.edges.size
  if m == 0 then (Q2.zero, Q.zero)
  else
    let v0 := (cell.edges.getD (t % m) ⟨Q2.zero, []⟩).v
    let v1 := (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v
    let a : Q2 := ⟨Q.sub v1.y v0.y, Q.neg (Q.sub v1.x v0.x)⟩
    let b := Q2.dot a v0
    (a, b)

def checkFarkasGen {α : Type} (valid : α → Bool) (getHP : α → Q2 × Q)
    (terms : List (α × Q)) (targetA : Q2) (targetB : Q) : Bool :=
  let okEntries := terms.all fun (idx, lam) =>
    valid idx && Q.posDen lam && Q.le Q.zero lam
  if !okEntries then false else
  let sumA := terms.foldl (fun acc (idx, lam) =>
    let hp := getHP idx
    Q2.add acc (Q2.smul lam hp.1)) Q2.zero
  let sumB := terms.foldl (fun acc (idx, lam) =>
    let hp := getHP idx
    Q.add acc (Q.mul lam hp.2)) Q.zero
  Q2.eq sumA targetA && Q.le sumB targetB

def requiredPairs (M : Nat) (sites : Array SiteCert) (rGap : Nat) : List (Nat × Nat × Int × Int) :=
  let r : Int := (rGap : Int)
  let shifts := (List.range (2 * rGap + 1)).flatMap fun (a : Nat) =>
    (List.range (2 * rGap + 1)).map fun (b : Nat) =>
      ((a : Int) - r, (b : Int) - r)
  (List.range M).flatMap fun i =>
    (List.range M).flatMap fun j =>
      if i ≤ j && (sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color == (sites.getD j ⟨Q2.zero, Q.zero, 0⟩).color then
        shifts.filterMap fun (t1, t2) =>
          if i == j && (t1 < 0 || (t1 == 0 && t2 ≤ 0)) then none
          else some (i, j, t1, t2)
      else []

def checkSepsList (cert : PeriodicCert) :
    List (Nat × Nat × Int × Int) → List SepCert → Bool
  | [], [] => true
  | (i, j, t1, t2) :: reqs, sep :: seps =>
    let okIdx := sep.i == i && sep.j == j && sep.t1 == t1 && sep.t2 == t2
    let okDen := Q2.posDen sep.n && Q.posDen sep.lVal && Q.posDen sep.uVal
    let ci := cert.cells.getD i ⟨Q2.zero, #[]⟩
    let cj := cert.cells.getD j ⟨Q2.zero, #[]⟩
    let cColor := (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color
    let dSq := cert.dSqByColor.getD cColor Q.zero
    let okFI := checkFarkasGen (fun idx => decide (idx < ci.edges.size)) (edgeHP ci)
      sep.farkasI sep.n sep.lVal
    let atVec := cert.matA.mulQ2 (Q2.ofInt t1 t2)
    let rhsJ := Q.sub (Q2.dot sep.n atVec) sep.uVal
    let okFJ := checkFarkasGen (fun idx => decide (idx < cj.edges.size)) (edgeHP cj)
      sep.farkasJ (Q2.neg sep.n) rhsJ
    let nSq := Q2.normSq sep.n
    let delta := Q.sub sep.uVal sep.lVal
    let okSep := Q.lt sep.lVal sep.uVal && Q.lt Q.zero nSq &&
      Q.lt (Q.mul dSq nSq) (Q.mul delta delta)
    okIdx && okDen && okFI && okFJ && okSep && checkSepsList cert reqs seps
  | _, _ => false

def checkCellVerts (cell : CellCert) : Bool :=
  (List.range cell.edges.size).all fun t => Q2.posDen (cell.edges.getD t ⟨Q2.zero, []⟩).v

def checkCellCentroid (cell : CellCert) : Bool :=
  let m := cell.edges.size
  let sumV := (List.range m).foldl (fun acc t =>
    Q2.add acc (cell.edges.getD t ⟨Q2.zero, []⟩).v) Q2.zero
  Q2.eq (Q2.smul (Q.ofInt (m : Int)) cell.origin) sumV

def checkCellCCW (cell : CellCert) : Bool :=
  let m := cell.edges.size
  (List.range m).all fun t =>
    let v0 := (cell.edges.getD t ⟨Q2.zero, []⟩).v
    let v1 := (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v
    Q.lt Q.zero (Q2.det2 (Q2.sub v0 cell.origin) (Q2.sub v1 cell.origin))

def checkCellEdges (cert : PeriodicCert) (i : Nat) (cell : CellCert) : Bool :=
  let M := cert.sites.size
  let m := cell.edges.size
  let rN : Int := (cert.rNbr : Int)
  (List.range m).all fun t =>
    let e := cell.edges.getD t ⟨Q2.zero, []⟩
    let hp := edgeHP cell t
    checkFarkasGen
      (fun (j, s1, s2) => decide (j < M ∧ -rN ≤ s1 ∧ s1 ≤ rN ∧ -rN ≤ s2 ∧ s2 ≤ rN))
      (bisectorHP cert i)
      e.farkas hp.1 hp.2

def checkCellDiam (cert : PeriodicCert) (i : Nat) (cell : CellCert) : Bool :=
  let m := cell.edges.size
  let cColor := (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color
  let dSq := cert.dSqByColor.getD cColor Q.zero
  let pts := cell.origin :: ((List.range m).map fun t => (cell.edges.getD t ⟨Q2.zero, []⟩).v)
  pts.all fun a => pts.all fun b => Q.lt (Q2.distSq a b) dSq

def checkCell (cert : PeriodicCert) (i : Nat) : Bool :=
  let cell := cert.cells.getD i ⟨Q2.zero, #[]⟩
  Q2.posDen cell.origin && decide (3 ≤ cell.edges.size) &&
  checkCellVerts cell && checkCellCentroid cell && checkCellCCW cell &&
  checkCellEdges cert i cell && checkCellDiam cert i cell

def checkDims (cert : PeriodicCert) : Bool :=
  let M := cert.sites.size
  let k := cert.k
  0 < k && 0 < M && cert.cells.size == M &&
  cert.dSqByColor.size == k && cert.bSpanSqByColor.size == k

def checkAdet (cert : PeriodicCert) : Bool :=
  Mat2Q.posDen cert.matA && cert.matA.det.num != 0

def checkDens (cert : PeriodicCert) : Bool :=
  Q.posDen cert.lambdaMin && Q.posDen cert.bCornerSq &&
  Q.posDen cert.c0Bound && Q.posDen cert.dInnerSq

def checkColorsSites (cert : PeriodicCert) : Bool :=
  let M := cert.sites.size
  let k := cert.k
  let okColors := (List.range k).all fun c =>
    let dSq := cert.dSqByColor.getD c Q.zero
    let bSq := cert.bSpanSqByColor.getD c Q.zero
    Q.posDen dSq && Q.posDen bSq && Q.le Q.zero dSq && Q.le Q.zero bSq
  let okSites := (List.range M).all fun i =>
    let s := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
    Q2.posDen s.p && Q.posDen s.w && s.color < k
  okColors && okSites

def checkGram (cert : PeriodicCert) : Bool :=
  let v1 := cert.matA.c1
  let v2 := cert.matA.c2
  let g00 := Q2.normSq v1
  let g01 := Q2.dot v1 v2
  let g11 := Q2.normSq v2
  Q.lt Q.zero cert.lambdaMin && Q.lt cert.lambdaMin g00 &&
    Q.le (Q.mul g01 g01) (Q.mul (Q.sub g00 cert.lambdaMin) (Q.sub g11 cert.lambdaMin))

def checkC0 (cert : PeriodicCert) : Bool :=
  let v1 := cert.matA.c1
  let v2 := cert.matA.c2
  let corners := [Q2.zero, v1, v2, Q2.add v1 v2]
  let s0 := cert.sites.getD 0 ⟨Q2.zero, Q.zero, 0⟩
  corners.all fun c => Q.le (Q.sub (Q2.distSq c s0.p) s0.w) cert.c0Bound

def checkCorner (cert : PeriodicCert) : Bool :=
  let M := cert.sites.size
  let v1 := cert.matA.c1
  let v2 := cert.matA.c2
  let corners := [Q2.zero, v1, v2, Q2.add v1 v2]
  corners.all fun c => (List.range M).all fun i =>
    let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
    Q.le (Q2.distSq c si.p) cert.bCornerSq

def checkDInner (cert : PeriodicCert) : Bool :=
  let M := cert.sites.size
  Q.le Q.zero cert.bCornerSq && Q.le Q.zero cert.dInnerSq &&
    (List.range M).all fun i =>
      let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
      Q.le (Q.add cert.c0Bound si.w) cert.dInnerSq

def checkRInner (cert : PeriodicCert) : Bool :=
  let rIn1 : Int := ((cert.rInner + 1 : Nat) : Int)
  let uInSq := Q.mul cert.lambdaMin (Q.ofInt (rIn1 * rIn1))
  Q.lt (Q.add cert.bCornerSq cert.dInnerSq) uInSq &&
    Q.lt (Q.mul (Q.ofInt 4) (Q.mul cert.bCornerSq cert.dInnerSq))
         (Q.sq (Q.sub (Q.sub uInSq cert.bCornerSq) cert.dInnerSq))

def checkSpans (cert : PeriodicCert) : Bool :=
  let M := cert.sites.size
  (List.range M).all fun i => (List.range M).all fun j =>
    let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
    let sj := cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩
    if si.color != sj.color then true else
    let bSq := cert.bSpanSqByColor.getD si.color Q.zero
    let ci := cert.cells.getD i ⟨Q2.zero, #[]⟩
    let cj := cert.cells.getD j ⟨Q2.zero, #[]⟩
    let ptsI := ci.origin :: ((List.range ci.edges.size).map fun t => (ci.edges.getD t ⟨Q2.zero, []⟩).v)
    let ptsJ := cj.origin :: ((List.range cj.edges.size).map fun t => (cj.edges.getD t ⟨Q2.zero, []⟩).v)
    ptsI.all fun a => ptsJ.all fun b => Q.le (Q2.distSq a b) bSq

def checkRGap (cert : PeriodicCert) : Bool :=
  let k := cert.k
  let rG1 : Int := ((cert.rGap + 1 : Nat) : Int)
  let uGapSq := Q.mul cert.lambdaMin (Q.ofInt (rG1 * rG1))
  (List.range k).all fun c =>
    let dSq := cert.dSqByColor.getD c Q.zero
    let bSq := cert.bSpanSqByColor.getD c Q.zero
    Q.lt (Q.add bSq dSq) uGapSq &&
      Q.lt (Q.mul (Q.ofInt 4) (Q.mul bSq dSq))
           (Q.sq (Q.sub (Q.sub uGapSq bSq) dSq))

def verifyPeriodicCert (cert : PeriodicCert) : Bool :=
  checkDims cert && checkAdet cert && checkDens cert &&
  decide (cert.rInner + cert.rNbr ≤ cert.rBox) && checkColorsSites cert &&
  checkGram cert && checkC0 cert && checkCorner cert && checkDInner cert && checkRInner cert &&
  (List.range cert.sites.size).all (checkCell cert) &&
  checkSpans cert && checkRGap cert &&
  checkSepsList cert (requiredPairs cert.sites.size cert.sites cert.rGap) cert.seps

/-! ## Soundness Proof of `verifyPeriodicCert` -/

section Soundness

variable {R : Type u} [ArchOrderedField R]

private theorem all_range_iff (n : Nat) (p : Nat → Bool) :
    (List.range n).all p = true ↔ ∀ i, i < n → p i = true := by
  simp [List.all_eq_true, List.mem_range]

private theorem all_list_iff {α : Type _} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  simp [List.all_eq_true]

private theorem candList_mem (M rBox i : Nat) (s1 s2 : Int)
    (hi : i < M) (hs1 : -(rBox : Int) ≤ s1 ∧ s1 ≤ (rBox : Int))
    (hs2 : -(rBox : Int) ≤ s2 ∧ s2 ≤ (rBox : Int)) :
    (i, s1, s2) ∈ candList M rBox := by
  unfold candList
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_flatMap]
  let a := (s1 + (rBox : Int)).toNat
  let b := (s2 + (rBox : Int)).toNat
  have ha : (a : Int) - (rBox : Int) = s1 := by
    have : 0 ≤ s1 + (rBox : Int) := by omega
    dsimp [a]; omega
  have hb : (b : Int) - (rBox : Int) = s2 := by
    have : 0 ≤ s2 + (rBox : Int) := by omega
    dsimp [b]; omega
  have ha_lt : a < 2 * rBox + 1 := by dsimp [a]; omega
  have hb_lt : b < 2 * rBox + 1 := by dsimp [b]; omega
  refine ⟨a, List.mem_range.mpr ha_lt, ?_⟩
  rw [List.mem_map]
  exact ⟨b, List.mem_range.mpr hb_lt, by
    change (i, (a : Int) - (rBox : Int), (b : Int) - (rBox : Int)) = (i, s1, s2)
    rw [ha, hb]⟩

private theorem mem_candList {M rBox : Nat} {c : Nat × Int × Int}
    (hc : c ∈ candList M rBox) :
    c.1 < M ∧ -(rBox : Int) ≤ c.2.1 ∧ c.2.1 ≤ (rBox : Int) ∧
      -(rBox : Int) ≤ c.2.2 ∧ c.2.2 ≤ (rBox : Int) := by
  unfold candList at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨i, hi, hc⟩ := hc
  rw [List.mem_flatMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  rw [List.mem_map] at hc
  obtain ⟨b, hb, heq⟩ := hc
  rw [List.mem_range] at hi ha hb
  rw [← heq]
  dsimp only
  omega

private theorem argminCand_mem (cert : PeriodicCert) (x0 : R × R)
    (all : List (Nat × Int × Int)) (best : Nat × Int × Int) (cs : List (Nat × Int × Int))
    (hb : best ∈ all) (hcs : ∀ c ∈ cs, c ∈ all) :
    argminCand cert x0 best cs ∈ all := by
  induction cs generalizing best with
  | nil => exact hb
  | cons c cs' ih =>
    unfold argminCand
    split
    · exact ih c (hcs c (by simp)) (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    · exact ih best hb (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private theorem argminCand_le (cert : PeriodicCert) (x0 : R × R)
    (best : Nat × Int × Int) (cs : List (Nat × Int × Int)) :
    ∀ cand ∈ (best :: cs), candPowDist cert x0 (argminCand cert x0 best cs) ≤ candPowDist cert x0 cand := by
  induction cs generalizing best with
  | nil =>
    intro cand hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact le_refl_r _
  | cons c0 cs' ih =>
    intro cand hc
    unfold argminCand
    split
    · next hlt =>
      have ih_c0 := ih c0
      cases List.mem_cons.mp hc with
      | inl heq =>
        rw [heq]
        exact le_trans_r (ih_c0 c0 (by simp)) (le_of_lt_r hlt)
      | inr hmem => exact ih_c0 cand hmem
    · next hnlt =>
      have hle : candPowDist cert x0 best ≤ candPowDist cert x0 c0 := by
        cases lt_or_ge_r (candPowDist cert x0 c0) (candPowDist cert x0 best) with
        | inl h => exact absurd h hnlt
        | inr h => exact h
      have ih_b := ih best
      cases List.mem_cons.mp hc with
      | inl heq => rw [heq]; exact ih_b best (by simp)
      | inr hmem =>
        cases List.mem_cons.mp hmem with
        | inl heq => rw [heq]; exact le_trans_r (ih_b best (by simp)) hle
        | inr hmem' => exact ih_b cand (List.mem_cons_of_mem best hmem')

private theorem winnerCand_mem_and_le (cert : PeriodicCert) (x0 : R × R) (hM : 0 < cert.sites.size) :
    winnerCand cert x0 ∈ candList cert.sites.size cert.rBox ∧
    ∀ c ∈ candList cert.sites.size cert.rBox,
      candPowDist cert x0 (winnerCand cert x0) ≤ candPowDist cert x0 c := by
  have h0 : (0, (0 : Int), (0 : Int)) ∈ candList cert.sites.size cert.rBox :=
    candList_mem cert.sites.size cert.rBox 0 0 0 hM (by omega) (by omega)
  cases hlist : candList cert.sites.size cert.rBox with
  | nil => rw [hlist] at h0; cases h0
  | cons c0 cs =>
    unfold winnerCand
    rw [hlist]
    dsimp only
    constructor
    · exact argminCand_mem cert x0 (c0 :: cs) c0 cs (by simp) (fun x hx => List.mem_cons_of_mem c0 hx)
    · intro c hc
      exact argminCand_le cert x0 c0 cs c hc

private theorem farkasGen_sound {α : Type} (valid : α → Bool) (getHP : α → Q2 × Q)
    (terms : List (α × Q)) (targetA : Q2) (targetB : Q)
    (hgetDen : ∀ idx, valid idx = true → Q2.posDen (getHP idx).1 = true ∧ Q.posDen (getHP idx).2 = true)
    (hchk : checkFarkasGen valid getHP terms targetA targetB = true)
    (htA : Q2.posDen targetA = true) (htB : Q.posDen targetB = true)
    (z : R × R)
    (hz : ∀ idx, valid idx = true → dotR (evalQ2 (getHP idx).1) z ≤ evalQ (getHP idx).2) :
    dotR (evalQ2 targetA) z ≤ evalQ targetB := by
  unfold checkFarkasGen at hchk
  dsimp at hchk
  have hokEntries : terms.all (fun (idx, lam) => valid idx && Q.posDen lam && Q.le Q.zero lam) = true := by
    cases h : terms.all (fun (idx, lam) => valid idx && Q.posDen lam && Q.le Q.zero lam)
    · simp [h] at hchk
    · rfl
  rw [hokEntries] at hchk
  dsimp at hchk
  simp only [Bool.and_eq_true, Q2.eq] at hchk
  obtain ⟨⟨hAx, hAy⟩, hBle⟩ := hchk
  let sumA := terms.foldl (fun acc (idx, lam) =>
    let hp := getHP idx
    Q2.add acc (Q2.smul lam hp.1)) Q2.zero
  let sumB := terms.foldl (fun acc (idx, lam) =>
    let hp := getHP idx
    Q.add acc (Q.mul lam hp.2)) Q.zero
  have hfold : ∀ (ts : List (α × Q)) (accA : Q2) (accB : Q),
      Q2.posDen accA = true → Q.posDen accB = true →
      (∀ p ∈ ts, valid p.1 = true ∧ Q.posDen p.2 = true ∧ Q.le Q.zero p.2 = true) →
      let resA := ts.foldl (fun acc (idx, lam) => Q2.add acc (Q2.smul lam (getHP idx).1)) accA
      let resB := ts.foldl (fun acc (idx, lam) => Q.add acc (Q.mul lam (getHP idx).2)) accB
      Q2.posDen resA = true ∧ Q.posDen resB = true ∧
      dotR (evalQ2 resA) z - evalQ resB ≤ dotR (evalQ2 accA) z - evalQ accB := by
    intro ts
    induction ts with
    | nil =>
      intro accA accB hA hB _
      exact ⟨hA, hB, le_refl_r _⟩
    | cons p ps ih =>
      intro accA accB hA hB hts
      simp only [List.foldl]
      have hp := hts p (by simp)
      have hps : ∀ q ∈ ps, valid q.1 = true ∧ Q.posDen q.2 = true ∧ Q.le Q.zero q.2 = true :=
        fun q hq => hts q (List.mem_cons_of_mem p hq)
      have hden := hgetDen p.1 hp.1
      have hlam_nonneg : (0 : R) ≤ evalQ p.2 := by
        have := evalQ_le_of_le (R := R) (by decide) (posDen_iff.mp hp.2.1) hp.2.2
        rwa [evalQ_zero] at this
      have hA' : Q2.posDen (Q2.add accA (Q2.smul p.2 (getHP p.1).1)) = true :=
        posDen_Q2_add hA (posDen_Q2_smul hp.2.1 hden.1)
      have hB' : Q.posDen (Q.add accB (Q.mul p.2 (getHP p.1).2)) = true :=
        posDen_add hB (posDen_mul hp.2.1 hden.2)
      obtain ⟨hrA, hrB, hrle⟩ := ih _ _ hA' hB' hps
      refine ⟨hrA, hrB, le_trans_r hrle ?_⟩
      have hstep_dot : dotR (evalQ2 (R := R) (Q2.add accA (Q2.smul p.2 (getHP p.1).1))) z =
          dotR (evalQ2 accA) z + evalQ p.2 * dotR (evalQ2 (getHP p.1).1) z := by
        rw [evalQ2_add hA (posDen_Q2_smul hp.2.1 hden.1), evalQ2_smul hp.2.1 hden.1]
        simp only [dotR, addR2, smulR2, left_distrib_r, right_distrib_r, mul_assoc_r]
        ac_rfl
      have hstep_b : evalQ (R := R) (Q.add accB (Q.mul p.2 (getHP p.1).2)) =
          evalQ accB + evalQ p.2 * evalQ (getHP p.1).2 := by
        rw [evalQ_add (posDen_iff.mp hB) (den_pos_mul (posDen_iff.mp hp.2.1) (posDen_iff.mp hden.2)),
            evalQ_mul (posDen_iff.mp hp.2.1) (posDen_iff.mp hden.2)]
      rw [hstep_dot, hstep_b, sub_add_eq_sub_sub_r]
      have hz_p := sub_nonneg_of_le_r (hz p.1 hp.1)
      have hterm := mul_nonneg_r hlam_nonneg hz_p
      rw [left_distrib_sub] at hterm
      have heq : dotR (evalQ2 accA) z + evalQ p.2 * dotR (evalQ2 (getHP p.1).1) z -
          evalQ accB - evalQ p.2 * evalQ (getHP p.1).2 =
          (dotR (evalQ2 accA) z - evalQ accB) -
          (evalQ p.2 * evalQ (getHP p.1).2 - evalQ p.2 * dotR (evalQ2 (getHP p.1).1) z) := by
        simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
      rw [heq]
      apply le_of_sub_nonneg_r
      rwa [sub_sub_cancel_r]
  have hterms_ok : ∀ p ∈ terms, valid p.1 = true ∧ Q.posDen p.2 = true ∧ Q.le Q.zero p.2 = true := by
    intro p hp
    have := (all_list_iff terms _).mp hokEntries p hp
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have h0A : Q2.posDen Q2.zero = true := by decide
  have h0B : Q.posDen Q.zero = true := by decide
  obtain ⟨hsumADen, hsumBDen, hdiff⟩ := hfold terms Q2.zero Q.zero h0A h0B hterms_ok
  have hz0 : dotR (evalQ2 (R := R) Q2.zero) z - evalQ Q.zero = 0 := by
    change (evalQ Q.zero * z.1 + evalQ Q.zero * z.2) - evalQ Q.zero = 0
    simp only [evalQ_zero, zero_mul_r, add_zero_r, sub_self_r]
  rw [hz0] at hdiff
  have hdot_le := le_of_sub_nonneg_r (by
    have := neg_nonneg_of_nonpos_r hdiff
    rwa [neg_sub_r] at this)
  have hsumA_eq : evalQ2 (R := R) sumA = evalQ2 targetA := by
    simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at hsumADen htA
    exact Prod.ext (evalQ_eq_of_eq hsumADen.1 htA.1 hAx)
                   (evalQ_eq_of_eq hsumADen.2 htA.2 hAy)
  have hsumB_le : evalQ (R := R) sumB ≤ evalQ targetB :=
    evalQ_le_of_le (posDen_iff.mp hsumBDen) (posDen_iff.mp htB) hBle
  rw [← hsumA_eq]
  exact le_trans_r hdot_le hsumB_le

private theorem posDen_Q_ofInt (n : Int) : Q.posDen (Q.ofInt n) = true := by
  simp [Q.posDen, Q.ofInt]

private theorem posDen_Q2_ofInt (s1 s2 : Int) : Q2.posDen (Q2.ofInt s1 s2) = true := by
  simp [Q2.posDen, Q2.ofInt, Q.posDen, Q.ofInt]

private theorem bisectorHP_posDen (cert : PeriodicCert)
    (hA : cert.matA.posDen = true)
    (hsites : ∀ i < cert.sites.size, Q2.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
                                     Q.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true)
    {i j : Nat} (hi : i < cert.sites.size) (hj : j < cert.sites.size) (s1 s2 : Int) :
    Q2.posDen (bisectorHP cert i (j, s1, s2)).1 = true ∧
    Q.posDen (bisectorHP cert i (j, s1, s2)).2 = true := by
  unfold bisectorHP
  dsimp only
  have hsi := hsites i hi
  have hsj := hsites j hj
  have hA1 : Q2.posDen cert.matA.c1 = true := (Bool.and_eq_true _ _).mp hA |>.1
  have hA2 : Q2.posDen cert.matA.c2 = true := (Bool.and_eq_true _ _).mp hA |>.2
  have h2 : Q.posDen (Q.ofInt 2) = true := by decide
  have hs_x : Q.posDen (Q2.ofInt s1 s2).x = true := posDen_Q_ofInt s1
  have hs_y : Q.posDen (Q2.ofInt s1 s2).y = true := posDen_Q_ofInt s2
  have hmat : Q2.posDen (cert.matA.mulQ2 (Q2.ofInt s1 s2)) = true :=
    posDen_Q2_add (posDen_Q2_smul hs_x hA1) (posDen_Q2_smul hs_y hA2)
  have hpj : Q2.posDen (Q2.add (cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩).p
      (cert.matA.mulQ2 (Q2.ofInt s1 s2))) = true :=
    posDen_Q2_add hsj.1 hmat
  have ha : Q2.posDen (Q2.smul (Q.ofInt 2)
      (Q2.sub (Q2.add (cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩).p (cert.matA.mulQ2 (Q2.ofInt s1 s2)))
              (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p)) = true :=
    posDen_Q2_smul h2 (posDen_Q2_sub hpj hsi.1)
  have hnorm_j : Q.posDen (Q2.normSq (Q2.add (cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩).p
      (cert.matA.mulQ2 (Q2.ofInt s1 s2)))) = true :=
    posDen_Q2_normSq hpj
  have hnorm_i : Q.posDen (Q2.normSq (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p) = true :=
    posDen_Q2_normSq hsi.1
  exact ⟨ha, posDen_sub (posDen_sub hnorm_j hsj.2) (posDen_sub hnorm_i hsi.2)⟩

private theorem edgeHP_posDen (cell : CellCert)
    (hverts : ∀ t < cell.edges.size, Q2.posDen (cell.edges.getD t ⟨Q2.zero, []⟩).v = true)
    (t : Nat) : Q2.posDen (edgeHP cell t).1 = true ∧ Q.posDen (edgeHP cell t).2 = true := by
  unfold edgeHP
  dsimp
  split
  · decide
  · next hm =>
    have hm_pos : 0 < cell.edges.size := by
      cases h : cell.edges.size with
      | zero => simp [h] at hm
      | succ k => exact Nat.succ_pos k
    have hv0 := hverts (t % cell.edges.size) (Nat.mod_lt _ hm_pos)
    have hv1 := hverts ((t + 1) % cell.edges.size) (Nat.mod_lt _ hm_pos)
    simp only [Q2.posDen, Bool.and_eq_true] at hv0 hv1 ⊢
    have hax : Q.posDen (Q.sub (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.y
        (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.y) = true :=
      posDen_sub hv1.2 hv0.2
    have hay : Q.posDen (Q.neg (Q.sub (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.x
        (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.x)) = true :=
      posDen_neg (posDen_sub hv1.1 hv0.1)
    exact ⟨⟨hax, hay⟩, posDen_add (posDen_mul hax hv0.1) (posDen_mul hay hv0.2)⟩

private theorem bisector_ineq_of_powDist_le (cert : PeriodicCert)
    (hA : cert.matA.posDen = true)
    (hsites : ∀ i < cert.sites.size, Q2.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
                                     Q.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true)
    {i j : Nat} (hi : i < cert.sites.size) (hj : j < cert.sites.size) (s1 s2 : Int)
    (z : R × R)
    (hle : candPowDist cert z (i, 0, 0) ≤ candPowDist cert z (j, s1, s2)) :
    dotR (evalQ2 (bisectorHP cert i (j, s1, s2)).1) z ≤
      evalQ (bisectorHP cert i (j, s1, s2)).2 := by
  let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
  let sj := cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩
  let piR : R × R := evalQ2 si.p
  let wiR : R := evalQ si.w
  let qQ := Q2.add sj.p (cert.matA.mulQ2 (Q2.ofInt s1 s2))
  let qR : R × R := evalQ2 qQ
  let wjR : R := evalQ sj.w
  have hsi := hsites i hi
  have hsj := hsites j hj
  have hA1 : Q2.posDen cert.matA.c1 = true := (Bool.and_eq_true _ _).mp hA |>.1
  have hA2 : Q2.posDen cert.matA.c2 = true := (Bool.and_eq_true _ _).mp hA |>.2
  have hmul_den : Q2.posDen (cert.matA.mulQ2 (Q2.ofInt s1 s2)) = true :=
    posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt s1) hA1) (posDen_Q2_smul (posDen_Q_ofInt s2) hA2)
  have hqR_eq : qR = candCenter cert (j, s1, s2) := by
    simp only [qR, qQ, candCenter]
    rw [evalQ2_add hsj.1 hmul_den, Mat2Q.evalQ2_mulQ2 hA (posDen_Q2_ofInt s1 s2)]
    simp only [evalQ2, Q2.ofInt, evalQ_ofInt]
  have hpiR_eq : piR = candCenter cert (i, 0, 0) := by
    simp only [piR, candCenter, Mat2Q.mulR, ofInt_zero_r, smulR2, zero_mul_r, addR2, add_zero_r]
    rfl
  have hpow : distSqR z piR - wiR ≤ distSqR z qR - wjR := by
    change candPowDist cert z (i, 0, 0) ≤ candPowDist cert z (j, s1, s2) at hle
    unfold candPowDist at hle
    rwa [← hpiR_eq, ← hqR_eq] at hle
  have hexp : ∀ p : R × R, distSqR z p = normSqR z + normSqR p - (dotR p z + dotR p z) := by
    intro p
    rw [distSqR, sq_sub_r, sq_sub_r]
    simp only [normSqR, dotR, sub_eq_add_neg_r, neg_add_r]
    ac_rfl
  rw [hexp piR, hexp qR] at hpow
  have hsub := add_le_add_left_r (-(normSqR z)) hpow
  have hcancel : ∀ a b c : R, -(normSqR z) + ((normSqR z + a - b) - c) = a - b - c := by
    intro a b c
    apply eq_of_add_neg_pair (t := normSqR z)
    simp only [sub_eq_add_neg_r]
    ac_rfl
  have hsub' : normSqR piR - (dotR piR z + dotR piR z) - wiR ≤
      normSqR qR - (dotR qR z + dotR qR z) - wjR := by
    rw [hcancel (normSqR piR) (dotR piR z + dotR piR z) wiR,
        hcancel (normSqR qR) (dotR qR z + dotR qR z) wjR] at hsub
    exact hsub
  have hrearr : (dotR qR z + dotR qR z) - (dotR piR z + dotR piR z) ≤
      (normSqR qR - wjR) - (normSqR piR - wiR) := by
    apply le_of_sub_nonneg_r
    have h0 := sub_nonneg_of_le_r hsub'
    have heq : (normSqR qR - wjR - (normSqR piR - wiR)) -
        ((dotR qR z + dotR qR z) - (dotR piR z + dotR piR z)) =
        (normSqR qR - (dotR qR z + dotR qR z) - wjR) -
        (normSqR piR - (dotR piR z + dotR piR z) - wiR) := by
      simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
    rwa [heq]
  have hqDen : Q2.posDen qQ = true := posDen_Q2_add hsj.1 hmul_den
  have hlhs_eq : dotR (evalQ2 (R := R) (bisectorHP cert i (j, s1, s2)).1) z =
      (dotR qR z + dotR qR z) - (dotR piR z + dotR piR z) := by
    unfold bisectorHP
    dsimp
    change dotR (evalQ2 (Q2.smul (Q.ofInt 2) (Q2.sub qQ si.p))) z = _
    rw [evalQ2_smul (by decide) (posDen_Q2_sub hqDen hsi.1),
        evalQ2_sub hqDen hsi.1, evalQ_ofInt]
    simp only [dotR, smulR2, subR2, two_mul_eq_add_self, left_distrib_r, right_distrib_r,
               sub_eq_add_neg_r, neg_add_r, mul_neg_r, neg_mul_r]
    ac_rfl
  have hrhs_eq : evalQ (R := R) (bisectorHP cert i (j, s1, s2)).2 =
      (normSqR qR - wjR) - (normSqR piR - wiR) := by
    unfold bisectorHP
    dsimp
    change evalQ (Q.sub (Q.sub (Q2.normSq qQ) sj.w) (Q.sub (Q2.normSq si.p) si.w)) = _
    have hnq : Q.posDen (Q2.normSq qQ) = true := posDen_Q2_normSq hqDen
    have hni : Q.posDen (Q2.normSq si.p) = true := posDen_Q2_normSq hsi.1
    rw [evalQ_sub (posDen_iff.mp (posDen_sub hnq hsj.2)) (posDen_iff.mp (posDen_sub hni hsi.2)),
        evalQ_sub (posDen_iff.mp hnq) (posDen_iff.mp hsj.2),
        evalQ_sub (posDen_iff.mp hni) (posDen_iff.mp hsi.2),
        evalQ_normSq hqDen, evalQ_normSq hsi.1]
  rw [hlhs_eq, hrhs_eq]
  exact hrearr

private theorem checkSepsList_mem (cert : PeriodicCert)
    (reqs : List (Nat × Nat × Int × Int)) (seps : List SepCert)
    (hchk : checkSepsList cert reqs seps = true)
    {i j : Nat} {t1 t2 : Int} (hmem : (i, j, t1, t2) ∈ reqs) :
    ∃ sep ∈ seps,
      sep.i = i ∧ sep.j = j ∧ sep.t1 = t1 ∧ sep.t2 = t2 ∧
      checkSepsList cert [(i, j, t1, t2)] [sep] = true := by
  induction reqs generalizing seps with
  | nil => cases hmem
  | cons r reqs' ih =>
    cases seps with
    | nil => simp [checkSepsList] at hchk
    | cons sep seps' =>
      unfold checkSepsList at hchk
      simp only [Bool.and_eq_true] at hchk
      have hok_id := hchk.1.1.1.1.1
      have htail := hchk.2
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        refine ⟨sep, by simp, ?_, ?_, ?_, ?_, ?_⟩
        · exact beq_iff_eq.mp hok_id.1.1.1
        · exact beq_iff_eq.mp hok_id.1.1.2
        · exact beq_iff_eq.mp hok_id.1.2
        · exact beq_iff_eq.mp hok_id.2
        · unfold checkSepsList
          simp only [Bool.and_eq_true]
          exact ⟨hchk.1, rfl⟩
      | inr hmem' =>
        obtain ⟨s, hs_mem, hs_eq⟩ := ih seps' htail hmem'
        exact ⟨s, List.mem_cons_of_mem sep hs_mem, hs_eq⟩

private theorem requiredPairs_mem {M : Nat} {sites : Array SiteCert} {rGap : Nat}
    {i j : Nat} {t1 t2 : Int}
    (hi : i < M) (hj : j < M) (hij : i ≤ j)
    (hcol : (sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color = (sites.getD j ⟨Q2.zero, Q.zero, 0⟩).color)
    (ht1 : -(rGap : Int) ≤ t1 ∧ t1 ≤ (rGap : Int))
    (ht2 : -(rGap : Int) ≤ t2 ∧ t2 ≤ (rGap : Int))
    (hne : ¬ (i = j ∧ (t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0)))) :
    (i, j, t1, t2) ∈ requiredPairs M sites rGap := by
  unfold requiredPairs
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  have hcond : (decide (i ≤ j) && ((sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color ==
      (sites.getD j ⟨Q2.zero, Q.zero, 0⟩).color)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hij, hcol⟩
  rw [if_pos hcond, List.mem_filterMap]
  let a := (t1 + (rGap : Int)).toNat
  let b := (t2 + (rGap : Int)).toNat
  have ha : (a : Int) - (rGap : Int) = t1 := by
    have : 0 ≤ t1 + (rGap : Int) := by omega
    dsimp [a]; omega
  have hb : (b : Int) - (rGap : Int) = t2 := by
    have : 0 ≤ t2 + (rGap : Int) := by omega
    dsimp [b]; omega
  have ha_lt : a < 2 * rGap + 1 := by dsimp [a]; omega
  have hb_lt : b < 2 * rGap + 1 := by dsimp [b]; omega
  refine ⟨(t1, t2), ?_, ?_⟩
  · rw [List.mem_flatMap]
    refine ⟨a, List.mem_range.mpr ha_lt, ?_⟩
    rw [List.mem_map]
    exact ⟨b, List.mem_range.mpr hb_lt, by
      rw [ha, hb]⟩
  · have hskip : (decide (i = j) && (decide (t1 < 0) || (decide (t1 = 0) && decide (t2 ≤ 0)))) = false := by
      simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
      intro hij'
      constructor
      · intro h1; exact hne ⟨hij', Or.inl h1⟩
      · intro h0 h2; exact hne ⟨hij', Or.inr ⟨h0, h2⟩⟩
    dsimp only
    have hfalse : ((i == j) && (decide (t1 < 0) || ((t1 == 0) && decide (t2 ≤ 0)))) = false := by
      simpa [beq_iff_eq] using hskip
    rw [if_neg (by simp [hfalse])]

private theorem orientR_eq_edgeHP (v0 v1 z : R × R) :
    let a : R × R := (v1.2 - v0.2, -(v1.1 - v0.1))
    let b : R := dotR a v0
    dotR a z ≤ b ↔ 0 ≤ orientR v0 v1 z := by
  intro a b
  have heq : orientR v0 v1 z = b - dotR a z := by
    simp only [orientR, det2R, subR2, dotR, a, b, sub_eq_add_neg_r, left_distrib_r, right_distrib_r,
               neg_add_r, mul_neg_r, neg_mul_r, neg_neg_r]
    ac_rfl
  constructor
  · intro hle; rw [heq]; exact sub_nonneg_of_le_r hle
  · intro hge; rw [heq] at hge; exact le_of_sub_nonneg_r hge

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hneg hneg

private theorem foldl_map_eq {α β γ : Type _} (xs : List α) (f : α → β) (g : γ → β → γ) (acc : γ) :
    xs.foldl (fun a x => g a (f x)) acc = (xs.map f).foldl g acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs' ih => exact ih (g acc (f x))

private theorem list_foldl_Q2_add_posDen (xs : List Q2) (acc : Q2)
    (hacc : Q2.posDen acc = true) (hxs : ∀ x ∈ xs, Q2.posDen x = true) :
    Q2.posDen (xs.foldl Q2.add acc) = true := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs' ih =>
    exact ih _ (posDen_Q2_add hacc (hxs x (by simp))) (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem list_foldl_Q2_add_eval {R : Type u} [ArchOrderedField R]
    (xs : List Q2) (acc : Q2)
    (hacc : Q2.posDen acc = true) (hxs : ∀ x ∈ xs, Q2.posDen x = true) :
    evalQ2 (R := R) (xs.foldl Q2.add acc) = (xs.map evalQ2).foldl addR2 (evalQ2 acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.foldl, List.map]
    rw [ih _ (posDen_Q2_add hacc (hxs x (by simp))) (fun y hy => hxs y (List.mem_cons_of_mem x hy)),
        evalQ2_add hacc (hxs x (by simp))]

private theorem list_foldl_subR2 {R : Type u} [ArchOrderedField R]
    (xs : List (R × R)) (o acc : R × R) :
    (xs.map (fun v => subR2 v o)).foldl addR2 acc =
    subR2 (xs.foldl addR2 acc) (smulR2 (ofIntR (xs.length : Int)) o) := by
  have hacc_sub : ∀ (ys : List (R × R)) (a1 a2 b : R × R),
      (ys.foldl addR2 (addR2 a1 (subR2 b a2))) =
      subR2 (ys.foldl addR2 (addR2 a1 b)) a2 := by
    intro ys
    induction ys with
    | nil =>
      intro a1 a2 b
      simp only [List.foldl, addR2, subR2]
      apply Prod.ext <;> (simp only [sub_eq_add_neg_r]; ac_rfl)
    | cons y ys' ihy =>
      intro a1 a2 b
      simp only [List.foldl]
      have hl : addR2 (addR2 a1 b) y = addR2 (addR2 a1 y) b := by
        simp only [addR2]; apply Prod.ext <;> ac_rfl
      have h2 : addR2 (addR2 a1 (subR2 b a2)) y = addR2 (addR2 a1 y) (subR2 b a2) := by
        simp only [addR2, subR2, sub_eq_add_neg_r]; apply Prod.ext <;> ac_rfl
      rw [h2, ihy (addR2 a1 y) a2 b, hl]
  induction xs generalizing acc with
  | nil =>
    have hz : ((0 : Nat) : Int) = 0 := rfl
    simp only [List.map, List.foldl, List.length_nil, hz, ofInt_zero_r, smulR2, zero_mul_r, subR2]
    apply Prod.ext <;> simp only [sub_eq_add_neg_r, neg_zero_r, add_zero_r]
  | cons x xs' ih =>
    simp only [List.map, List.foldl, List.length_cons]
    rw [ih, hacc_sub]
    have hstep_len : ((xs'.length + 1 : Nat) : Int) = (xs'.length : Int) + 1 := by
      change Int.ofNat (xs'.length + 1) = Int.ofNat xs'.length + 1; rfl
    rw [hstep_len, ofInt_add_r, ofInt_one_r]
    simp only [subR2, smulR2]
    apply Prod.ext <;>
    · simp only [right_distrib_r, one_mul_r, sub_eq_add_neg_r, neg_add_r]; ac_rfl

private theorem edgeHP_eval {R : Type u} [ArchOrderedField R] (cell : CellCert) (t : Nat)
    (hm : 0 < cell.edges.size)
    (hv0 : Q2.posDen (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v = true)
    (hv1 : Q2.posDen (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v = true) :
    evalQ2 (R := R) (edgeHP cell t).1 =
      ((evalQ2 (R := R) (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v).2 -
       (evalQ2 (R := R) (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v).2,
      -((evalQ2 (R := R) (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v).1 -
        (evalQ2 (R := R) (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v).1)) ∧
    evalQ (R := R) (edgeHP cell t).2 =
      dotR (evalQ2 (R := R) (edgeHP cell t).1)
           (evalQ2 (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v) := by
  unfold edgeHP
  have hm_nz : (cell.edges.size == 0) = false := by simp [Nat.ne_of_gt hm]
  rw [if_neg (by simp [hm_nz])]
  dsimp only
  have hv0' := hv0
  have hv1' := hv1
  simp only [Q2.posDen, Bool.and_eq_true] at hv0' hv1'
  have ha_den : Q2.posDen ⟨Q.sub (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.y
      (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.y,
      Q.neg (Q.sub (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.x
      (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.x)⟩ = true := by
    simp only [Q2.posDen, Bool.and_eq_true]
    exact ⟨posDen_sub hv1'.2 hv0'.2, posDen_neg (posDen_sub hv1'.1 hv0'.1)⟩
  have hv0x : 0 < (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.x.den := posDen_iff.mp hv0'.1
  have hv0y : 0 < (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.y.den := posDen_iff.mp hv0'.2
  have hv1x : 0 < (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.x.den := posDen_iff.mp hv1'.1
  have hv1y : 0 < (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.y.den := posDen_iff.mp hv1'.2
  refine ⟨Prod.ext (evalQ_sub hv1y hv0y) ?_, evalQ_dot ha_den hv0⟩
  dsimp only [evalQ2]
  rw [evalQ_neg, evalQ_sub hv1x hv0x]

/-- Main soundness theorem: if `verifyPeriodicCert cert = true`, then for EVERY Archimedean
    ordered field `R`, `powerColoring cert` avoids distance `d_c` for every color `c : Fin cert.k`. -/
theorem periodic_coloring_valid_of_cert (cert : PeriodicCert) [NeZero cert.k]
    (hcert : verifyPeriodicCert cert = true)
    (R : Type u) [ArchOrderedField R] (x y : R × R)
    (hsame : powerColoring cert x = powerColoring cert y) :
    distSqR x y ≠ evalQ (dSqOf cert (powerColoring cert x)) := by
  unfold verifyPeriodicCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hdims := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hAdet := hcert.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hdens := hcert.1.1.1.1.1.1.1.1.1.1.1.2
  have hrBox_ge : cert.rInner + cert.rNbr ≤ cert.rBox := hcert.1.1.1.1.1.1.1.1.1.1.2
  have hcol_sites := hcert.1.1.1.1.1.1.1.1.1.2
  have hGram := hcert.1.1.1.1.1.1.1.1.2
  have hC0 := hcert.1.1.1.1.1.1.1.2
  have hCorner := hcert.1.1.1.1.1.1.2
  have hDInner := hcert.1.1.1.1.1.2
  have hRInner := hcert.1.1.1.1.2
  have hCells_all := (all_range_iff cert.sites.size _).mp hcert.1.1.1.2
  have hSpans_all := hcert.1.1.2
  have hRGap_all := hcert.1.2
  have hSeps_ok := hcert.2
  unfold checkDims at hdims
  unfold checkAdet at hAdet
  unfold checkDens at hdens
  unfold checkColorsSites at hcol_sites
  unfold checkGram at hGram
  unfold checkC0 at hC0
  unfold checkCorner at hCorner
  unfold checkDInner at hDInner
  unfold checkRInner at hRInner
  unfold checkSpans at hSpans_all
  unfold checkRGap at hRGap_all
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
    at hdims hAdet hdens hcol_sites
  have hM_pos : 0 < cert.sites.size := hdims.1.1.1.2
  have hcells_sz : cert.cells.size = cert.sites.size := hdims.1.1.2
  have hA_pos : cert.matA.posDen = true := hAdet.1
  have hA_det_nz : cert.matA.det.num ≠ 0 := hAdet.2
  have hlam_pos : Q.posDen cert.lambdaMin = true := hdens.1.1.1
  have hbc_pos : Q.posDen cert.bCornerSq = true := hdens.1.1.2
  have hc0_pos : Q.posDen cert.c0Bound = true := hdens.1.2
  have hdi_pos : Q.posDen cert.dInnerSq = true := hdens.2
  have hcolors_ok : ∀ c < cert.k,
      Q.posDen (cert.dSqByColor.getD c Q.zero) = true ∧
      Q.posDen (cert.bSpanSqByColor.getD c Q.zero) = true ∧
      Q.le Q.zero (cert.dSqByColor.getD c Q.zero) = true ∧
      Q.le Q.zero (cert.bSpanSqByColor.getD c Q.zero) = true := by
    intro c hc
    have h1 := (all_range_iff cert.k _).mp hcol_sites.1 c hc
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have hsites_ok : ∀ i < cert.sites.size,
      Q2.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
      Q.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true ∧
      (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color < cert.k := by
    intro i hi
    have h1 := (all_range_iff cert.sites.size _).mp hcol_sites.2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hsites_den : ∀ i < cert.sites.size,
      Q2.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
      Q.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true :=
    fun i hi => ⟨(hsites_ok i hi).1, (hsites_ok i hi).2.1⟩
  have hRGap_all := (all_range_iff cert.k _).mp hRGap_all

  -- Gram bound in R
  have hv1_den : Q2.posDen cert.matA.c1 = true := (Bool.and_eq_true _ _).mp hA_pos |>.1
  have hv2_den : Q2.posDen cert.matA.c2 = true := (Bool.and_eq_true _ _).mp hA_pos |>.2
  have hgram_R : ∀ t1 t2 : R,
      evalQ (R := R) cert.lambdaMin * (t1 * t1 + t2 * t2) ≤
      normSqR (cert.matA.mulR (t1, t2)) := by
    intro t1 t2
    simp only [Bool.and_eq_true] at hGram
    have hg00_den : Q.posDen (Q2.normSq cert.matA.c1) = true := posDen_Q2_normSq hv1_den
    have hg11_den : Q.posDen (Q2.normSq cert.matA.c2) = true := posDen_Q2_normSq hv2_den
    have hg01_den : Q.posDen (Q2.dot cert.matA.c1 cert.matA.c2) = true := posDen_Q2_dot hv1_den hv2_den
    have hlt00 : evalQ (R := R) cert.lambdaMin < normSqR (evalQ2 cert.matA.c1) := by
      have := evalQ_lt_of_lt (R := R) (posDen_iff.mp hlam_pos) (posDen_iff.mp hg00_den) hGram.1.2
      rwa [evalQ_normSq hv1_den] at this
    have hdet_le : dotR (evalQ2 (R := R) cert.matA.c1) (evalQ2 cert.matA.c2) *
        dotR (evalQ2 (R := R) cert.matA.c1) (evalQ2 cert.matA.c2) ≤
        (normSqR (evalQ2 cert.matA.c1) - evalQ cert.lambdaMin) *
        (normSqR (evalQ2 cert.matA.c2) - evalQ cert.lambdaMin) := by
      have hsub1 := posDen_sub hg00_den hlam_pos
      have hsub2 := posDen_sub hg11_den hlam_pos
      have hle := evalQ_le_of_le (R := R) (posDen_iff.mp (posDen_mul hg01_den hg01_den))
        (posDen_iff.mp (posDen_mul hsub1 hsub2)) hGram.2
      rw [evalQ_mul (posDen_iff.mp hg01_den) (posDen_iff.mp hg01_den),
          evalQ_mul (posDen_iff.mp hsub1) (posDen_iff.mp hsub2),
          evalQ_sub (posDen_iff.mp hg00_den) (posDen_iff.mp hlam_pos),
          evalQ_sub (posDen_iff.mp hg11_den) (posDen_iff.mp hlam_pos),
          evalQ_dot hv1_den hv2_den, evalQ_normSq hv1_den, evalQ_normSq hv2_den] at hle
      exact hle
    exact gram_quad_ge (evalQ2 cert.matA.c1) (evalQ2 cert.matA.c2) (evalQ cert.lambdaMin) t1 t2 hlt00 hdet_le

  -- Helper: fundamental domain reduction + polygon containment for any point `p : R × R`
  have reduce_and_contain : ∀ p : R × R,
      ∃ (n1 n2 : Int) (idx : Nat) (s1 s2 : Int) (z : R × R)
        (t : Nat) (ht : t < (cert.cells.getD idx ⟨Q2.zero, #[]⟩).edges.size) (α β γ : R),
        idx < cert.sites.size ∧
        p = addR2 z (cert.matA.mulR (ofIntR (n1 + s1), ofIntR (n2 + s2))) ∧
        (powerColoring cert p).1 = (cert.sites.getD idx ⟨Q2.zero, Q.zero, 0⟩).color ∧
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        let cell := cert.cells.getD idx ⟨Q2.zero, #[]⟩
        let m := cell.edges.size
        0 < m ∧
        z = addR2 (smulR2 α (evalQ2 cell.origin))
              (addR2 (smulR2 β (evalQ2 (cell.edges.getD t ⟨Q2.zero, []⟩).v))
                     (smulR2 γ (evalQ2 (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v))) ∧
        (∀ eIdx < m, dotR (evalQ2 (edgeHP cell eIdx).1) z ≤ evalQ (edgeHP cell eIdx).2) := by
    intro p
    let u := cert.matA.inv.mulR p
    let n1 := floorR u.1
    let n2 := floorR u.2
    let p0 := reduceToFund cert p
    let w := winnerCand cert p0
    have hwin := winnerCand_mem_and_le cert p0 hM_pos
    have hw_mem := mem_candList hwin.1
    have hidx_lt : w.1 < cert.sites.size := hw_mem.1
    let u01 : R := u.1 - ofIntR n1
    let u02 : R := u.2 - ofIntR n2
    have hu01_nonneg : 0 ≤ u01 := sub_nonneg_of_le_r (ArchOrderedField.floor_le u.1)
    have hu01_le1 : u01 ≤ 1 := by
      have hlt : u.1 < ofIntR n1 + 1 := ArchOrderedField.lt_floor_add_one u.1
      have h1 : u.1 - ofIntR n1 < 1 := by
        have hsub := sub_pos_of_lt_r hlt
        have heq : ofIntR n1 + 1 - u.1 = 1 - (u.1 - ofIntR n1) := by
          simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
        rw [heq] at hsub
        exact lt_of_sub_pos_r hsub
      exact le_of_lt_r h1
    have hu02_nonneg : 0 ≤ u02 := sub_nonneg_of_le_r (ArchOrderedField.floor_le u.2)
    have hu02_le1 : u02 ≤ 1 := by
      have hlt : u.2 < ofIntR n2 + 1 := ArchOrderedField.lt_floor_add_one u.2
      have h1 : u.2 - ofIntR n2 < 1 := by
        have hsub := sub_pos_of_lt_r hlt
        have heq : ofIntR n2 + 1 - u.2 = 1 - (u.2 - ofIntR n2) := by
          simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
        rw [heq] at hsub
        exact lt_of_sub_pos_r hsub
      exact le_of_lt_r h1
    have hp0_eq : p0 = cert.matA.mulR (u01, u02) := by
      have hp_inv := Mat2Q.mulR_mulInv cert.matA hA_pos hA_det_nz p
      change subR2 p (cert.matA.mulR (ofIntR n1, ofIntR n2)) =
          cert.matA.mulR (u.1 - ofIntR n1, u.2 - ofIntR n2)
      calc
        subR2 p (cert.matA.mulR (ofIntR n1, ofIntR n2))
            = subR2 (cert.matA.mulR (cert.matA.inv.mulR p)) (cert.matA.mulR (ofIntR n1, ofIntR n2)) := by
                rw [hp_inv]
        _   = cert.matA.mulR (u.1 - ofIntR n1, u.2 - ofIntR n2) := by
                rw [← Mat2Q.mulR_sub]; rfl
    -- Corner distance helper directly in R
    have hcorner_dist : ∀ (qQ : Q2) (B : R),
        (∀ c ∈ [Q2.zero, cert.matA.c1, cert.matA.c2, Q2.add cert.matA.c1 cert.matA.c2],
          distSqR (evalQ2 c) (evalQ2 qQ) ≤ B) →
        distSqR p0 (evalQ2 qQ) ≤ B := by
      intro qQ B hcs
      have hd00 : distSqR (0, 0) (evalQ2 qQ) ≤ B := by
        have h := hcs Q2.zero (by simp)
        simpa [evalQ2, Q2.zero, evalQ_zero] using h
      have hd10 := hcs cert.matA.c1 (by simp)
      have hd01 := hcs cert.matA.c2 (by simp)
      have hd11 : distSqR (addR2 (evalQ2 cert.matA.c1) (evalQ2 cert.matA.c2)) (evalQ2 qQ) ≤ B := by
        have h := hcs (Q2.add cert.matA.c1 cert.matA.c2) (by simp)
        rwa [evalQ2_add hv1_den hv2_den] at h
      rw [hp0_eq]
      exact distSqR_unitSquare_le (evalQ2 cert.matA.c1) (evalQ2 cert.matA.c2) (evalQ2 qQ)
        u01 u02 B hu01_nonneg hu01_le1 hu02_nonneg hu02_le1 hd00 hd10 hd01 hd11
    have hcorner_mem_den : ∀ c ∈ [Q2.zero, cert.matA.c1, cert.matA.c2, Q2.add cert.matA.c1 cert.matA.c2],
        Q2.posDen c = true := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · decide
      · exact hv1_den
      · exact hv2_den
      · exact posDen_Q2_add hv1_den hv2_den
    -- Prove candPowDist cert p0 (0, 0, 0) ≤ evalQ cert.c0Bound
    have hpow0_le' : candPowDist cert p0 (0, 0, 0) ≤ evalQ cert.c0Bound := by
      let s0 := cert.sites.getD 0 ⟨Q2.zero, Q.zero, 0⟩
      have hs0 := hsites_den 0 hM_pos
      have hc0_all := (all_list_iff _ _).mp hC0
      have hdist : distSqR p0 (evalQ2 s0.p) ≤ evalQ cert.c0Bound + evalQ s0.w := by
        apply hcorner_dist s0.p (evalQ cert.c0Bound + evalQ s0.w)
        intro c hc
        have hc_den := hcorner_mem_den c hc
        have hd_den := posDen_Q2_distSq hc_den hs0.1
        have hle := evalQ_le_of_le (R := R) (posDen_iff.mp (posDen_sub hd_den hs0.2))
          (posDen_iff.mp hc0_pos) (hc0_all c hc)
        rw [evalQ_sub (posDen_iff.mp hd_den) (posDen_iff.mp hs0.2),
            evalQ_distSq hc_den hs0.1] at hle
        have h1 := add_le_add_right_r hle (evalQ s0.w)
        rwa [sub_add_cancel_r] at h1
      have hsub := add_le_add_right_r hdist (-evalQ s0.w)
      rw [add_assoc_r, add_neg_r, add_zero_r] at hsub
      have hc0_eq : candCenter (R := R) cert (0, 0, 0) = evalQ2 s0.p := by
        simp [candCenter, s0, Mat2Q.mulR, ofInt_zero_r, smulR2, zero_mul_r, addR2, add_zero_r]
      change distSqR p0 (candCenter cert (0, 0, 0)) - evalQ s0.w ≤ evalQ cert.c0Bound
      rwa [hc0_eq]
    -- Bound ||s_x||_∞ ≤ rInner
    have hs_in_box : -(cert.rInner : Int) ≤ w.2.1 ∧ w.2.1 ≤ (cert.rInner : Int) ∧
        -(cert.rInner : Int) ≤ w.2.2 ∧ w.2.2 ≤ (cert.rInner : Int) := by
      apply Classical.byContradiction
      intro hnot
      have hsq_ge : (((cert.rInner + 1 : Nat) : Int)) * (((cert.rInner + 1 : Nat) : Int)) ≤
          w.2.1 * w.2.1 + w.2.2 * w.2.2 := by
        have h1 : (cert.rInner : Int) + 1 ≤ w.2.1 ∨ w.2.1 ≤ -((cert.rInner : Int) + 1) ∨
            (cert.rInner : Int) + 1 ≤ w.2.2 ∨ w.2.2 ≤ -((cert.rInner : Int) + 1) := by omega
        have sq_mono : ∀ a b : Int, 0 ≤ a → a ≤ b → a * a ≤ b * b := fun a b ha hab =>
          Int.mul_le_mul hab hab ha (Int.le_trans ha hab)
        have hpos_r : (0 : Int) ≤ ((cert.rInner + 1 : Nat) : Int) := by omega
        rcases h1 with h | h | h | h
        · have hs := sq_mono _ _ hpos_r h
          have hw2 := int_sq_nonneg w.2.2
          omega
        · have hs := sq_mono _ (-w.2.1) hpos_r (by omega)
          have heq : (-w.2.1) * (-w.2.1) = w.2.1 * w.2.1 := Int.neg_mul_neg _ _
          have hw2 := int_sq_nonneg w.2.2
          omega
        · have hs := sq_mono _ _ hpos_r h
          have hw1 := int_sq_nonneg w.2.1
          omega
        · have hs := sq_mono _ (-w.2.2) hpos_r (by omega)
          have heq : (-w.2.2) * (-w.2.2) = w.2.2 * w.2.2 := Int.neg_mul_neg _ _
          have hw1 := int_sq_nonneg w.2.1
          omega
      have hsq_R : ofIntR (R := R) (((cert.rInner + 1 : Nat) : Int) * ((cert.rInner + 1 : Nat) : Int)) ≤
          ofIntR w.2.1 * ofIntR w.2.1 + ofIntR w.2.2 * ofIntR w.2.2 := by
        have := ofInt_le_r (R := R) hsq_ge
        simpa [ofInt_add_r, ofInt_mul_r] using this
      have hlam_nonneg : (0 : R) ≤ evalQ cert.lambdaMin := by
        have hg := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hGram).1 |>.1
        exact le_of_lt_r (by
          have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hlam_pos) hg
          rwa [evalQ_zero] at this)
      let uShift := cert.matA.mulR (ofIntR (R := R) w.2.1, ofIntR w.2.2)
      have hu_lb : evalQ (R := R) cert.lambdaMin *
          ofIntR (((cert.rInner + 1 : Nat) : Int) * ((cert.rInner + 1 : Nat) : Int)) ≤ normSqR uShift :=
        le_trans_r (mul_le_mul_of_nonneg_left_r hlam_nonneg hsq_R) (hgram_R (ofIntR w.2.1) (ofIntR w.2.2))
      let sw := cert.sites.getD w.1 ⟨Q2.zero, Q.zero, 0⟩
      have hsw := hsites_den w.1 hidx_lt
      let vOff := subR2 p0 (evalQ2 sw.p)
      have hv_ub : normSqR vOff ≤ evalQ cert.bCornerSq := by
        change distSqR p0 (evalQ2 sw.p) ≤ evalQ cert.bCornerSq
        apply hcorner_dist sw.p (evalQ cert.bCornerSq)
        intro c hc
        have hc_den := hcorner_mem_den c hc
        have hcall := (all_list_iff _ _).mp hCorner c hc
        have hi_le := (all_range_iff cert.sites.size _).mp hcall w.1 hidx_lt
        have hd_den := posDen_Q2_distSq hc_den hsw.1
        have hle := evalQ_le_of_le (R := R) (posDen_iff.mp hd_den) (posDen_iff.mp hbc_pos) hi_le
        rwa [evalQ_distSq hc_den hsw.1] at hle
      simp only [Bool.and_eq_true] at hDInner hRInner
      have hd_nonneg : (0 : R) ≤ evalQ cert.dInnerSq := by
        have := evalQ_le_of_le (R := R) (by decide) (posDen_iff.mp hdi_pos) hDInner.1.2
        rwa [evalQ_zero] at this
      let rIn1 : Int := ((cert.rInner + 1 : Nat) : Int)
      let uInSq := Q.mul cert.lambdaMin (Q.ofInt (rIn1 * rIn1))
      have huIn_den : Q.posDen uInSq = true := posDen_mul hlam_pos (posDen_Q_ofInt _)
      have hpos_in : evalQ (R := R) cert.bCornerSq + evalQ cert.dInnerSq <
          evalQ cert.lambdaMin * ofIntR (rIn1 * rIn1) := by
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_add hbc_pos hdi_pos))
          (posDen_iff.mp huIn_den) hRInner.1
        rw [evalQ_add (posDen_iff.mp hbc_pos) (posDen_iff.mp hdi_pos),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt _)), evalQ_ofInt] at hlt
        exact hlt
      have hdisc_in : ofIntR (R := R) 4 * evalQ cert.bCornerSq * evalQ cert.dInnerSq <
          (evalQ cert.lambdaMin * ofIntR (rIn1 * rIn1) - evalQ cert.bCornerSq - evalQ cert.dInnerSq) *
          (evalQ cert.lambdaMin * ofIntR (rIn1 * rIn1) - evalQ cert.bCornerSq - evalQ cert.dInnerSq) := by
        have h4d : Q.posDen (Q.mul (Q.ofInt 4) (Q.mul cert.bCornerSq cert.dInnerSq)) = true :=
          posDen_mul (by decide) (posDen_mul hbc_pos hdi_pos)
        have hsd : Q.posDen (Q.sub (Q.sub uInSq cert.bCornerSq) cert.dInnerSq) = true :=
          posDen_sub (posDen_sub huIn_den hbc_pos) hdi_pos
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp h4d) (posDen_iff.mp (posDen_mul hsd hsd)) hRInner.2
        rw [evalQ_mul (by decide) (posDen_iff.mp (posDen_mul hbc_pos hdi_pos)),
            evalQ_mul (posDen_iff.mp hbc_pos) (posDen_iff.mp hdi_pos), evalQ_ofInt,
            evalQ_mul (posDen_iff.mp hsd) (posDen_iff.mp hsd),
            evalQ_sub (posDen_iff.mp (posDen_sub huIn_den hbc_pos)) (posDen_iff.mp hdi_pos),
            evalQ_sub (posDen_iff.mp huIn_den) (posDen_iff.mp hbc_pos),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt _)), evalQ_ofInt] at hlt
        rwa [mul_assoc_r (ofIntR 4)]
      have hgt_di := normSq_sub_gt_of_bounds uShift vOff
        (evalQ cert.lambdaMin * ofIntR (rIn1 * rIn1)) (evalQ cert.bCornerSq) (evalQ cert.dInnerSq)
        hu_lb hv_ub hd_nonneg hpos_in hdisc_in
      have hd_eq : distSqR uShift vOff = distSqR p0 (candCenter cert w) := by
        rw [distSqR_comm]
        simp only [distSqR, vOff, uShift, subR2, candCenter, addR2]
        have h1 : (p0.1 - (evalQ2 sw.p).1) - (cert.matA.mulR (ofIntR w.2.1, ofIntR w.2.2)).1 =
            p0.1 - ((evalQ2 sw.p).1 + (cert.matA.mulR (ofIntR w.2.1, ofIntR w.2.2)).1) := by
          rw [sub_add_eq_sub_sub_r]
        have h2 : (p0.2 - (evalQ2 sw.p).2) - (cert.matA.mulR (ofIntR w.2.1, ofIntR w.2.2)).2 =
            p0.2 - ((evalQ2 sw.p).2 + (cert.matA.mulR (ofIntR w.2.1, ofIntR w.2.2)).2) := by
          rw [sub_add_eq_sub_sub_r]
        rw [h1, h2]
      rw [hd_eq] at hgt_di
      have hc0w : evalQ (R := R) cert.c0Bound + evalQ sw.w ≤ evalQ cert.dInnerSq := by
        have hi := (all_range_iff cert.sites.size _).mp hDInner.2 w.1 hidx_lt
        have hle := evalQ_le_of_le (R := R) (posDen_iff.mp (posDen_add hc0_pos hsw.2))
          (posDen_iff.mp hdi_pos) hi
        rwa [evalQ_add (posDen_iff.mp hc0_pos) (posDen_iff.mp hsw.2)] at hle
      have hc0_lt : evalQ (R := R) cert.c0Bound < candPowDist cert p0 w := by
        have hlt := lt_of_le_of_lt_r hc0w hgt_di
        have h1 := sub_pos_of_lt_r hlt
        have heq : distSqR p0 (candCenter cert w) - (evalQ cert.c0Bound + evalQ sw.w) =
            (distSqR p0 (candCenter cert w) - evalQ sw.w) - evalQ cert.c0Bound := by
          simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
        rw [heq] at h1
        exact lt_of_sub_pos_r h1
      have h0mem : (0, (0 : Int), (0 : Int)) ∈ candList cert.sites.size cert.rBox :=
        candList_mem cert.sites.size cert.rBox 0 0 0 hM_pos (by omega) (by omega)
      have hle_0 := hwin.2 (0, 0, 0) h0mem
      exact lt_irrefl_r (evalQ (R := R) cert.c0Bound) (lt_of_lt_of_le_r hc0_lt (le_trans_r hle_0 hpow0_le'))
    -- Translate to z = p0 - A (s1, s2)
    let aVec : R × R := cert.matA.mulR (ofIntR (R := R) n1, ofIntR (R := R) n2)
    let bVec : R × R := cert.matA.mulR (ofIntR (R := R) w.2.1, ofIntR (R := R) w.2.2)
    let z : R × R := subR2 p0 bVec
    have hp_eq : p = addR2 z (cert.matA.mulR (ofIntR (R := R) (n1 + w.2.1), ofIntR (R := R) (n2 + w.2.2))) := by
      have hsum_A : cert.matA.mulR (ofIntR (R := R) (n1 + w.2.1), ofIntR (R := R) (n2 + w.2.2)) =
          addR2 aVec bVec := by
        dsimp only [aVec, bVec]
        rw [ofInt_add_r (R := R), ofInt_add_r (R := R)]
        exact Mat2Q.mulR_add (R := R) cert.matA (ofIntR (R := R) n1, ofIntR (R := R) n2)
          (ofIntR (R := R) w.2.1, ofIntR (R := R) w.2.2)
      rw [hsum_A]
      simp only [z, p0, reduceToFund, addR2, subR2]
      change p = ((p.1 - aVec.1 - bVec.1) + (aVec.1 + bVec.1),
                  (p.2 - aVec.2 - bVec.2) + (aVec.2 + bVec.2))
      apply Prod.ext
      · symm; apply eq_of_add_neg_pair (t := aVec.1 + bVec.1)
        simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
      · symm; apply eq_of_add_neg_pair (t := aVec.2 + bVec.2)
        simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
    -- Show z satisfies all neighbor bisectors in [-rNbr, rNbr]^2
    have hbis_z : ∀ cand : Nat × Int × Int,
        (cand.1 < cert.sites.size ∧ -(cert.rNbr : Int) ≤ cand.2.1 ∧ cand.2.1 ≤ (cert.rNbr : Int) ∧
          -(cert.rNbr : Int) ≤ cand.2.2 ∧ cand.2.2 ≤ (cert.rNbr : Int)) →
        dotR (evalQ2 (bisectorHP cert w.1 cand).1) z ≤ evalQ (bisectorHP cert w.1 cand).2 := by
      intro cand ⟨hc_lt, hc1, hc1', hc2, hc2'⟩
      have hmem_shift : (cand.1, w.2.1 + cand.2.1, w.2.2 + cand.2.2) ∈ candList cert.sites.size cert.rBox :=
        candList_mem cert.sites.size cert.rBox cand.1 (w.2.1 + cand.2.1) (w.2.2 + cand.2.2)
          hc_lt (by omega) (by omega)
      have hle_p0 := hwin.2 _ hmem_shift
      have hshift_pow : ∀ (idx0 : Nat) (d1 d2 : Int),
          candPowDist cert p0 (idx0, w.2.1 + d1, w.2.2 + d2) =
          candPowDist cert z (idx0, d1, d2) := by
        intro idx0 d1 d2
        simp only [candPowDist, candCenter]
        congr 1
        have hA_sum : cert.matA.mulR (ofIntR (R := R) (w.2.1 + d1), ofIntR (R := R) (w.2.2 + d2)) =
            addR2 (cert.matA.mulR (ofIntR (R := R) w.2.1, ofIntR (R := R) w.2.2))
                  (cert.matA.mulR (ofIntR (R := R) d1, ofIntR (R := R) d2)) := by
          rw [ofInt_add_r (R := R), ofInt_add_r (R := R)]
          exact Mat2Q.mulR_add (R := R) cert.matA
            (ofIntR (R := R) w.2.1, ofIntR (R := R) w.2.2)
            (ofIntR (R := R) d1, ofIntR (R := R) d2)
        rw [hA_sum]
        simp only [distSqR, z, bVec, subR2, addR2]
        have hc : ∀ a b s t : R, a - (t + (b + s)) = (a - b) - (t + s) := by
          intro a b s t; simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
        rw [hc p0.1 _ _ _, hc p0.2 _ _ _]
      have hw0 : candPowDist cert z (w.1, 0, 0) = candPowDist cert p0 (w.1, w.2.1, w.2.2) := by
        have := hshift_pow w.1 0 0
        rw [Int.add_zero, Int.add_zero] at this
        exact this.symm
      rw [← hw0, hshift_pow cand.1 cand.2.1 cand.2.2] at hle_p0
      exact bisector_ineq_of_powDist_le cert hA_pos hsites_den hidx_lt hc_lt cand.2.1 cand.2.2 z hle_p0
    -- Unpack checkCell for cell w.1
    have hcell := hCells_all w.1 hidx_lt
    unfold checkCell at hcell
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
    let cell := cert.cells.getD w.1 ⟨Q2.zero, #[]⟩
    let m := cell.edges.size
    have hm_ge3 : 3 ≤ m := hcell.1.1.1.1.1.2
    have hm_pos : 0 < m := by omega
    have hokVerts : checkCellVerts cell = true := hcell.1.1.1.1.2
    unfold checkCellVerts at hokVerts
    have hverts_den : ∀ t < m, Q2.posDen (cell.edges.getD t ⟨Q2.zero, []⟩).v = true :=
      (all_range_iff m _).mp hokVerts
    have horig_den : Q2.posDen cell.origin = true := hcell.1.1.1.1.1.1
    have hokCentroid : checkCellCentroid cell = true := hcell.1.1.1.2
    unfold checkCellCentroid at hokCentroid
    have hokCCW_b : checkCellCCW cell = true := hcell.1.1.2
    unfold checkCellCCW at hokCCW_b
    have hokCCW := (all_range_iff m _).mp hokCCW_b
    have hokEdges_b : checkCellEdges cert w.1 cell = true := hcell.1.2
    unfold checkCellEdges at hokEdges_b
    have hokEdges := (all_range_iff m _).mp hokEdges_b
    -- Edge half-planes hold for z by Farkas
    let vsQ : List Q2 := (List.range m).map fun t => (cell.edges.getD t ⟨Q2.zero, []⟩).v
    let vsR : List (R × R) := vsQ.map evalQ2
    have hvsR_len : vsR.length = m := by simp [vsR, vsQ]
    have hvsR_get : ∀ (t : Nat) (ht : t < vsR.length),
        vsR[t]'ht = evalQ2 (cell.edges.getD t ⟨Q2.zero, []⟩).v := by
      intro t ht
      have htm : t < m := by omega
      simp [vsR, vsQ, htm]
    have hcentR : (vsR.map (fun v => subR2 v (evalQ2 cell.origin))).foldl addR2 (0, 0) = (0, 0) := by
      have hvsQ_den : ∀ x ∈ vsQ, Q2.posDen x = true := by
        intro x hx
        simp only [vsQ, List.mem_map, List.mem_range] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact hverts_den t ht
      have h0_den : Q2.posDen Q2.zero = true := by decide
      have hsumV_den : Q2.posDen (vsQ.foldl Q2.add Q2.zero) = true :=
        list_foldl_Q2_add_posDen vsQ Q2.zero h0_den hvsQ_den
      have hcent_eq : evalQ2 (R := R) (Q2.smul (Q.ofInt (m : Int)) cell.origin) =
          evalQ2 (R := R) (vsQ.foldl Q2.add Q2.zero) := by
        have hm_den : Q2.posDen (Q2.smul (Q.ofInt (m : Int)) cell.origin) = true :=
          posDen_Q2_smul (posDen_Q_ofInt _) horig_den
        have hfold_eq : (List.range m).foldl (fun acc t =>
            Q2.add acc (cell.edges.getD t ⟨Q2.zero, []⟩).v) Q2.zero = vsQ.foldl Q2.add Q2.zero :=
          foldl_map_eq (List.range m) (fun t => (cell.edges.getD t ⟨Q2.zero, []⟩).v) Q2.add Q2.zero
        have hokCentroid' : Q2.eq (Q2.smul (Q.ofInt (m : Int)) cell.origin) (vsQ.foldl Q2.add Q2.zero) = true := by
          rwa [← hfold_eq]
        simp only [Q2.eq, Bool.and_eq_true, Q2.posDen, posDen_iff] at hokCentroid' hm_den hsumV_den
        exact Prod.ext (evalQ_eq_of_eq hm_den.1 hsumV_den.1 hokCentroid'.1)
                       (evalQ_eq_of_eq hm_den.2 hsumV_den.2 hokCentroid'.2)
      have hsum_eval : evalQ2 (R := R) (vsQ.foldl Q2.add Q2.zero) =
          vsR.foldl addR2 (0, 0) := by
        rw [list_foldl_Q2_add_eval vsQ Q2.zero h0_den hvsQ_den]
        simp only [vsR, evalQ2, Q2.zero, evalQ_zero]
      rw [evalQ2_smul (posDen_Q_ofInt _) horig_den, evalQ_ofInt, hsum_eval] at hcent_eq
      rw [list_foldl_subR2 vsR (evalQ2 cell.origin) (0, 0), hvsR_len, ← hcent_eq]
      simp only [subR2, sub_self_r]
    have hccwR : ∀ t (ht : t < vsR.length),
        0 < det2R (subR2 (vsR[t]'ht) (evalQ2 cell.origin))
                  (subR2 (vsR[(t + 1) % vsR.length]'(Nat.mod_lt _ (by omega))) (evalQ2 cell.origin)) := by
      intro t ht
      have htm : t < m := by omega
      have hnxt : (t + 1) % m < m := Nat.mod_lt _ hm_pos
      have hmod_eq : (t + 1) % vsR.length = (t + 1) % m := by rw [hvsR_len]
      simp only [hmod_eq]
      rw [hvsR_get t ht, hvsR_get ((t + 1) % m) (by omega)]
      have hccw_t := hokCCW t htm
      have hd0 := posDen_Q2_sub (hverts_den t htm) horig_den
      have hd1 := posDen_Q2_sub (hverts_den ((t + 1) % m) hnxt) horig_den
      have hdet_den : Q.posDen (Q2.det2
          (Q2.sub (cell.edges.getD t ⟨Q2.zero, []⟩).v cell.origin)
          (Q2.sub (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v cell.origin)) = true := by
        simp only [Q2.posDen, Bool.and_eq_true] at hd0 hd1
        exact posDen_sub (posDen_mul hd0.1 hd1.2) (posDen_mul hd0.2 hd1.1)
      have hlt := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hdet_den) hccw_t
      rw [evalQ_zero, evalQ_det2 hd0 hd1, evalQ2_sub (hverts_den t htm) horig_den,
          evalQ2_sub (hverts_den ((t + 1) % m) hnxt) horig_den] at hlt
      exact hlt
    have hedges_dot_z : ∀ t (ht : t < m),
        dotR (evalQ2 (edgeHP cell t).1) z ≤ evalQ (edgeHP cell t).2 := by
      intro t ht
      have hfk_t := hokEdges t ht
      have hhp_den := edgeHP_posDen cell hverts_den t
      exact farkasGen_sound
        (fun (j, s1, s2) => decide (j < cert.sites.size ∧
            -(cert.rNbr : Int) ≤ s1 ∧ s1 ≤ (cert.rNbr : Int) ∧
            -(cert.rNbr : Int) ≤ s2 ∧ s2 ≤ (cert.rNbr : Int)))
        (bisectorHP cert w.1)
        (cell.edges.getD t ⟨Q2.zero, []⟩).farkas
        (edgeHP cell t).1 (edgeHP cell t).2
        (fun (j, s1, s2) hval => by
          simp only [decide_eq_true_eq] at hval
          exact bisectorHP_posDen cert hA_pos hsites_den hidx_lt hval.1 s1 s2)
        hfk_t hhp_den.1 hhp_den.2 z
        (fun (j, s1, s2) hval => by
          simp only [decide_eq_true_eq] at hval
          exact hbis_z (j, s1, s2) hval)
    have hedgesR : ∀ t (ht : t < vsR.length),
        0 ≤ orientR (vsR[t]'ht) (vsR[(t + 1) % vsR.length]'(Nat.mod_lt _ (by omega))) z := by
      intro t ht
      have htm : t < m := by omega
      have hnxt : (t + 1) % m < m := Nat.mod_lt _ hm_pos
      have hmod_eq : (t + 1) % vsR.length = (t + 1) % m := by rw [hvsR_len]
      simp only [hmod_eq]
      rw [hvsR_get t ht, hvsR_get ((t + 1) % m) (by omega)]
      have hdot_le := hedges_dot_z t htm
      have hv0_m : Q2.posDen (cell.edges.getD (t % m) ⟨Q2.zero, []⟩).v = true := by
        rw [Nat.mod_eq_of_lt htm]; exact hverts_den t htm
      have hv1_m : Q2.posDen (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v = true :=
        hverts_den ((t + 1) % m) hnxt
      have hpe := edgeHP_eval (R := R) cell t hm_pos hv0_m hv1_m
      have ht_mod : t % m = t := Nat.mod_eq_of_lt htm
      rw [ht_mod] at hpe
      rw [hpe.2, hpe.1] at hdot_le
      exact (orientR_eq_edgeHP _ _ z).mp hdot_le
    obtain ⟨t, ht_len, α, β, γ, hα, hβ, hγ, hsum1, hz_tri⟩ :=
      polygon_containment_barycentric (evalQ2 cell.origin) vsR z (by omega) hcentR hccwR hedgesR
    have ht_m : t < m := by omega
    have hnxt_eq : (t + 1) % vsR.length = (t + 1) % m := by rw [hvsR_len]
    have hnxt_len : (t + 1) % m < vsR.length := by rw [hvsR_len]; exact Nat.mod_lt _ hm_pos
    simp only [hnxt_eq] at hz_tri
    rw [hvsR_get t ht_len, hvsR_get ((t + 1) % m) hnxt_len] at hz_tri
    have hcol_eq : (powerColoring cert p).1 = (cert.sites.getD w.1 ⟨Q2.zero, Q.zero, 0⟩).color := by
      have hc_lt := (hsites_ok w.1 hidx_lt).2.2
      unfold powerColoring
      dsimp only
      exact Nat.mod_eq_of_lt hc_lt
    exact ⟨n1, n2, w.1, w.2.1, w.2.2, z, t, ht_m, α, β, γ, hidx_lt, hp_eq, hcol_eq,
      hα, hβ, hγ, hsum1, hm_pos, hz_tri, hedges_dot_z⟩

  -- Apply reduce_and_contain to x and y
  obtain ⟨nx1, nx2, ix, sx1, sx2, zx, tx, htx, αx, βx, γx, hix_lt, hx_eq, hcolx,
    hαx, hβx, hγx, hsumx, hmx_pos, hzx_tri, hzx_edges⟩ := reduce_and_contain x
  obtain ⟨ny1, ny2, jy, sy1, sy2, zy, ty, hty, αy, βy, γy, hjy_lt, hy_eq, hcoly,
    hαy, hβy, hγy, hsumy, hmy_pos, hzy_tri, hzy_edges⟩ := reduce_and_contain y
  have hcol_same : (cert.sites.getD ix ⟨Q2.zero, Q.zero, 0⟩).color =
      (cert.sites.getD jy ⟨Q2.zero, Q.zero, 0⟩).color := by
    rw [← hcolx, ← hcoly, hsame]
  let cColor := (cert.sites.getD ix ⟨Q2.zero, Q.zero, 0⟩).color
  have hcColor_lt : cColor < cert.k := (hsites_ok ix hix_lt).2.2
  have hdsq_eq : dSqOf cert (powerColoring cert x) = cert.dSqByColor.getD cColor Q.zero := by
    simp only [dSqOf, hcolx, cColor]
  rw [hdsq_eq]
  have hd_ok := hcolors_ok cColor hcColor_lt
  let dSqQ := cert.dSqByColor.getD cColor Q.zero
  let bSqQ := cert.bSpanSqByColor.getD cColor Q.zero
  let dSqR : R := evalQ dSqQ
  let bSqR : R := evalQ bSqQ

  -- Helper: checkCell gives diameter and edge half-planes for any site
  have cell_pts_mem : ∀ (idx : Nat) (hidx : idx < cert.sites.size) (t : Nat) (ht : t < (cert.cells.getD idx ⟨Q2.zero, #[]⟩).edges.size),
      let cell := cert.cells.getD idx ⟨Q2.zero, #[]⟩
      let pts := cell.origin :: ((List.range cell.edges.size).map fun k => (cell.edges.getD k ⟨Q2.zero, []⟩).v)
      cell.origin ∈ pts ∧
      (cell.edges.getD t ⟨Q2.zero, []⟩).v ∈ pts ∧
      (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v ∈ pts := by
    intro idx hidx t ht
    let cell := cert.cells.getD idx ⟨Q2.zero, #[]⟩
    have hm_pos : 0 < cell.edges.size := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
    refine ⟨by simp, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(t + 1) % cell.edges.size, List.mem_range.mpr (Nat.mod_lt _ hm_pos), rfl⟩)⟩

  have cell_pts_den : ∀ (idx : Nat), idx < cert.sites.size →
      ∀ q ∈ (cert.cells.getD idx ⟨Q2.zero, #[]⟩).origin ::
          ((List.range (cert.cells.getD idx ⟨Q2.zero, #[]⟩).edges.size).map
            fun k => ((cert.cells.getD idx ⟨Q2.zero, #[]⟩).edges.getD k ⟨Q2.zero, []⟩).v),
        Q2.posDen q = true := by
    intro idx hidx q hq
    have hcell := hCells_all idx hidx
    unfold checkCell at hcell
    simp only [Bool.and_eq_true] at hcell
    have horig_den := hcell.1.1.1.1.1.1
    have hvis := hcell.1.1.1.1.2
    unfold checkCellVerts at hvis
    cases List.mem_cons.mp hq with
    | inl heq => subst heq; exact horig_den
    | inr hmem =>
      rw [List.mem_map] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      rw [List.mem_range] at hk
      subst heq
      exact (all_range_iff _ _).mp hvis k hk

  -- Let t = (ny + sy) - (nx + sx)
  let t1 : Int := (ny1 + sy1) - (nx1 + sx1)
  let t2 : Int := (ny2 + sy2) - (nx2 + sx2)
  have hdist_xy_shift : distSqR x y =
      distSqR zx (addR2 zy (cert.matA.mulR (ofIntR t1, ofIntR t2))) := by
    rw [hx_eq, hy_eq]
    have hsub_int : subR2 (cert.matA.mulR (ofIntR (R := R) (ny1 + sy1), ofIntR (R := R) (ny2 + sy2)))
                          (cert.matA.mulR (ofIntR (R := R) (nx1 + sx1), ofIntR (R := R) (nx2 + sx2))) =
        cert.matA.mulR (ofIntR (R := R) t1, ofIntR (R := R) t2) := by
      rw [← Mat2Q.mulR_sub (R := R)]
      congr 1
      apply Prod.ext <;> (simp only [subR2, t1, t2, Int.sub_eq_add_neg, sub_eq_add_neg_r, ofInt_add_r (R := R), ofInt_neg_r (R := R)])
    simp only [distSqR, addR2]
    have hx_sub : (zx.1 + (cert.matA.mulR (ofIntR (R := R) (nx1 + sx1), ofIntR (R := R) (nx2 + sx2))).1) -
        (zy.1 + (cert.matA.mulR (ofIntR (R := R) (ny1 + sy1), ofIntR (R := R) (ny2 + sy2))).1) =
        zx.1 - (zy.1 + (cert.matA.mulR (ofIntR (R := R) t1, ofIntR (R := R) t2)).1) := by
      have h1 := congrArg Prod.fst hsub_int
      simp only [subR2] at h1
      rw [← h1]
      simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
    have hy_sub : (zx.2 + (cert.matA.mulR (ofIntR (R := R) (nx1 + sx1), ofIntR (R := R) (nx2 + sx2))).2) -
        (zy.2 + (cert.matA.mulR (ofIntR (R := R) (ny1 + sy1), ofIntR (R := R) (ny2 + sy2))).2) =
        zx.2 - (zy.2 + (cert.matA.mulR (ofIntR (R := R) t1, ofIntR (R := R) t2)).2) := by
      have h2 := congrArg Prod.snd hsub_int
      simp only [subR2] at h2
      rw [← h2]
      simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
    rw [hx_sub, hy_sub]

  -- Case split:
  -- 1) ix = jy and t1 = 0 and t2 = 0 (same cell: diam < d_c)
  -- 2) |t1| > rGap or |t2| > rGap (far periodic copy: gram + bSpanSq -> dist > d_c)
  -- 3) near periodic copy (Farkas separating hyperplane -> dist > d_c)
  by_cases hsame_copy : ix = jy ∧ t1 = 0 ∧ t2 = 0
  · obtain ⟨hix_jy, ht1z, ht2z⟩ := hsame_copy
    have hshift0 : cert.matA.mulR (ofIntR (R := R) t1, ofIntR t2) = (0, 0) := by
      simp [ht1z, ht2z, Mat2Q.mulR, ofInt_zero_r, smulR2, zero_mul_r, addR2, add_zero_r]
    rw [hshift0] at hdist_xy_shift
    have hdist_zx_zy : distSqR x y = distSqR zx zy := by
      simpa [addR2, add_zero_r] using hdist_xy_shift
    rw [hdist_zx_zy]
    have hcell_x := hCells_all ix hix_lt
    unfold checkCell at hcell_x
    simp only [Bool.and_eq_true] at hcell_x
    have hdiam_all := hcell_x.2
    unfold checkCellDiam at hdiam_all
    let cell := cert.cells.getD ix ⟨Q2.zero, #[]⟩
    let pts := cell.origin :: ((List.range cell.edges.size).map fun k => (cell.edges.getD k ⟨Q2.zero, []⟩).v)
    have hdiam_lt : ∀ a ∈ pts, ∀ b ∈ pts, distSqR (evalQ2 (R := R) a) (evalQ2 b) < dSqR := by
      intro a ha b hb
      have hq := (all_list_iff pts _).mp ((all_list_iff pts _).mp hdiam_all a ha) b hb
      have had := cell_pts_den ix hix_lt a ha
      have hbd := cell_pts_den ix hix_lt b hb
      have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_Q2_distSq had hbd)) (posDen_iff.mp hd_ok.1) hq
      rwa [evalQ_distSq had hbd] at hlt
    have hmem_x := cell_pts_mem ix hix_lt tx htx
    have hty' : ty < cell.edges.size := by simpa [hix_jy, cell] using hty
    have hmem_y := cell_pts_mem ix hix_lt ty hty'
    have hzy_tri' : zy = addR2 (smulR2 αy (evalQ2 cell.origin))
        (addR2 (smulR2 βy (evalQ2 (cell.edges.getD ty ⟨Q2.zero, []⟩).v))
               (smulR2 γy (evalQ2 (cell.edges.getD ((ty + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v))) := by
      simpa [hix_jy, cell] using hzy_tri
    rw [hzx_tri, hzy_tri']
    have hlt_dist := distSqR_conv3_pair_lt αx βx γx αy βy γy _ _ _ _ _ _ dSqR
      hαx hβx hγx hsumx hαy hβy hγy hsumy
      (hdiam_lt _ hmem_x.1 _ hmem_y.1) (hdiam_lt _ hmem_x.1 _ hmem_y.2.1) (hdiam_lt _ hmem_x.1 _ hmem_y.2.2)
      (hdiam_lt _ hmem_x.2.1 _ hmem_y.1) (hdiam_lt _ hmem_x.2.1 _ hmem_y.2.1) (hdiam_lt _ hmem_x.2.1 _ hmem_y.2.2)
      (hdiam_lt _ hmem_x.2.2 _ hmem_y.1) (hdiam_lt _ hmem_x.2.2 _ hmem_y.2.1) (hdiam_lt _ hmem_x.2.2 _ hmem_y.2.2)
    exact ne_of_lt_r hlt_dist

  -- Check if ||t||_∞ > rGap
  · by_cases ht_box : -(cert.rGap : Int) ≤ t1 ∧ t1 ≤ (cert.rGap : Int) ∧
        -(cert.rGap : Int) ≤ t2 ∧ t2 ≤ (cert.rGap : Int)
    · -- Near periodic copy: use SepCert (possibly swapping i and j)
      have sep_sound : ∀ (a b : Nat) (u1 u2 : Int) (za zb : R × R)
          (ha : a < cert.sites.size) (hb : b < cert.sites.size)
          (hza_edges : ∀ idx < (cert.cells.getD a ⟨Q2.zero, #[]⟩).edges.size,
            dotR (evalQ2 (edgeHP (cert.cells.getD a ⟨Q2.zero, #[]⟩) idx).1) za ≤
              evalQ (edgeHP (cert.cells.getD a ⟨Q2.zero, #[]⟩) idx).2)
          (hzb_edges : ∀ idx < (cert.cells.getD b ⟨Q2.zero, #[]⟩).edges.size,
            dotR (evalQ2 (edgeHP (cert.cells.getD b ⟨Q2.zero, #[]⟩) idx).1) zb ≤
              evalQ (edgeHP (cert.cells.getD b ⟨Q2.zero, #[]⟩) idx).2)
          (hmem_req : (a, b, u1, u2) ∈ requiredPairs cert.sites.size cert.sites cert.rGap)
          (hcol_ab : (cert.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color = cColor),
          dSqR < distSqR za (addR2 zb (cert.matA.mulR (ofIntR u1, ofIntR u2))) := by
        intro a b u1 u2 za zb ha hb hza_edges hzb_edges hmem_req hcol_ab
        obtain ⟨sep, _, rfl, rfl, rfl, rfl, hsep1⟩ := checkSepsList_mem cert _ _ hSeps_ok hmem_req
        unfold checkSepsList at hsep1
        simp only [Bool.and_eq_true] at hsep1
        have hn_den : Q2.posDen sep.n = true := hsep1.1.1.1.1.2.1.1
        have hl_den : Q.posDen sep.lVal = true := hsep1.1.1.1.1.2.1.2
        have hu_den : Q.posDen sep.uVal = true := hsep1.1.1.1.1.2.2
        have hfi := hsep1.1.1.1.2
        have hfj := hsep1.1.1.2
        have hlu_q := hsep1.1.2.1.1
        have hn2_q := hsep1.1.2.1.2
        have hgap_q := hsep1.1.2.2
        let ca := cert.cells.getD sep.i ⟨Q2.zero, #[]⟩
        let cb := cert.cells.getD sep.j ⟨Q2.zero, #[]⟩
        have hverts_a : ∀ t < ca.edges.size, Q2.posDen (ca.edges.getD t ⟨Q2.zero, []⟩).v = true := by
          have hca := hCells_all sep.i ha
          unfold checkCell at hca
          simp only [Bool.and_eq_true] at hca
          have hvis := hca.1.1.1.1.2
          unfold checkCellVerts at hvis
          exact (all_range_iff _ _).mp hvis
        have hverts_b : ∀ t < cb.edges.size, Q2.posDen (cb.edges.getD t ⟨Q2.zero, []⟩).v = true := by
          have hcb := hCells_all sep.j hb
          unfold checkCell at hcb
          simp only [Bool.and_eq_true] at hcb
          have hvis := hcb.1.1.1.1.2
          unfold checkCellVerts at hvis
          exact (all_range_iff _ _).mp hvis
        have hdot_za : dotR (evalQ2 sep.n) za ≤ evalQ sep.lVal :=
          farkasGen_sound (fun idx => decide (idx < ca.edges.size)) (edgeHP ca)
            sep.farkasI sep.n sep.lVal
            (fun idx _ => edgeHP_posDen ca hverts_a idx)
            hfi hn_den hl_den za
            (fun idx hidx => hza_edges idx (decide_eq_true_eq.mp hidx))
        let atQ := cert.matA.mulQ2 (Q2.ofInt sep.t1 sep.t2)
        have hat_den : Q2.posDen atQ = true :=
          posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt _) hv1_den) (posDen_Q2_smul (posDen_Q_ofInt _) hv2_den)
        have hrhs_den : Q.posDen (Q.sub (Q2.dot sep.n atQ) sep.uVal) = true :=
          posDen_sub (posDen_Q2_dot hn_den hat_den) hu_den
        have hneg_n_den : Q2.posDen (Q2.neg sep.n) = true := by
          simp only [Q2.posDen, Bool.and_eq_true] at hn_den ⊢
          exact ⟨posDen_neg hn_den.1, posDen_neg hn_den.2⟩
        have hdot_zb : dotR (evalQ2 (Q2.neg sep.n)) zb ≤ evalQ (Q.sub (Q2.dot sep.n atQ) sep.uVal) :=
          farkasGen_sound (fun idx => decide (idx < cb.edges.size)) (edgeHP cb)
            sep.farkasJ (Q2.neg sep.n) (Q.sub (Q2.dot sep.n atQ) sep.uVal)
            (fun idx _ => edgeHP_posDen cb hverts_b idx)
            hfj hneg_n_den hrhs_den zb
            (fun idx hidx => hzb_edges idx (decide_eq_true_eq.mp hidx))
        have hdot_zb' : evalQ sep.uVal ≤
            dotR (evalQ2 sep.n) (addR2 zb (cert.matA.mulR (ofIntR sep.t1, ofIntR sep.t2))) := by
          rw [evalQ2_neg, evalQ_sub (posDen_iff.mp (posDen_Q2_dot hn_den hat_den)) (posDen_iff.mp hu_den),
              evalQ_dot hn_den hat_den, Mat2Q.evalQ2_mulQ2 hA_pos (posDen_Q2_ofInt _ _)] at hdot_zb
          have hat_eq : evalQ2 (R := R) (Q2.ofInt sep.t1 sep.t2) = (ofIntR sep.t1, ofIntR sep.t2) :=
            Prod.ext (evalQ_ofInt sep.t1) (evalQ_ofInt sep.t2)
          rw [hat_eq] at hdot_zb
          have hlin : dotR (evalQ2 sep.n) (addR2 zb (cert.matA.mulR (ofIntR sep.t1, ofIntR sep.t2))) =
              dotR (evalQ2 sep.n) (cert.matA.mulR (ofIntR sep.t1, ofIntR sep.t2)) -
              dotR (negR2 (evalQ2 sep.n)) zb := by
            simp only [dotR, addR2, negR2, left_distrib_r, sub_eq_add_neg_r, neg_add_r, neg_mul_r, neg_neg_r]
            ac_rfl
          rw [hlin]
          have hsub := sub_nonneg_of_le_r hdot_zb
          have heq : dotR (evalQ2 sep.n) (cert.matA.mulR (ofIntR sep.t1, ofIntR sep.t2)) -
              evalQ sep.uVal - dotR (negR2 (evalQ2 sep.n)) zb =
              (dotR (evalQ2 sep.n) (cert.matA.mulR (ofIntR sep.t1, ofIntR sep.t2)) -
               dotR (negR2 (evalQ2 sep.n)) zb) - evalQ sep.uVal := by
            simp only [sub_eq_add_neg_r]; ac_rfl
          rw [heq] at hsub
          exact le_of_sub_nonneg_r hsub
        have hluR : evalQ (R := R) sep.lVal < evalQ sep.uVal :=
          evalQ_lt_of_lt (posDen_iff.mp hl_den) (posDen_iff.mp hu_den) hlu_q
        have hnSq_den := posDen_Q2_normSq hn_den
        have hn2R : (0 : R) < normSqR (evalQ2 sep.n) := by
          have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hnSq_den) hn2_q
          rwa [evalQ_zero, evalQ_normSq hn_den] at this
        have hgapR : dSqR * normSqR (evalQ2 sep.n) <
            (evalQ sep.uVal - evalQ sep.lVal) * (evalQ sep.uVal - evalQ sep.lVal) := by
          have hdelta_den := posDen_sub hu_den hl_den
          have hdsq_eq_sep : dSqQ = cert.dSqByColor.getD (cert.sites.getD sep.i ⟨Q2.zero, Q.zero, 0⟩).color Q.zero := by
            dsimp only [dSqQ]
            rw [hcol_ab]
          rw [← hdsq_eq_sep] at hgap_q
          have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_mul hd_ok.1 hnSq_den))
            (posDen_iff.mp (posDen_mul hdelta_den hdelta_den)) hgap_q
          rw [evalQ_mul (posDen_iff.mp hd_ok.1) (posDen_iff.mp hnSq_den),
              evalQ_mul (posDen_iff.mp hdelta_den) (posDen_iff.mp hdelta_den),
              evalQ_sub (posDen_iff.mp hu_den) (posDen_iff.mp hl_den), evalQ_normSq hn_den] at hlt
          exact hlt
        exact sep_distSq_gt (evalQ2 sep.n) za _ (evalQ sep.lVal) (evalQ sep.uVal) dSqR
          hdot_za hdot_zb' hluR hn2R hgapR
      by_cases hord : ix < jy ∨ (ix = jy ∧ ¬ (t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0)))
      · have hij : ix ≤ jy := by
          cases hord with
          | inl h => exact Nat.le_of_lt h
          | inr h => exact Nat.le_of_eq h.1
        have hne : ¬ (ix = jy ∧ (t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0))) := by
          intro ⟨heq, hor⟩
          cases hord with
          | inl hlt => omega
          | inr h => exact h.2 hor
        have hmem := requiredPairs_mem hix_lt hjy_lt hij hcol_same
          ⟨ht_box.1, ht_box.2.1⟩ ⟨ht_box.2.2.1, ht_box.2.2.2⟩ hne
        have hgt := sep_sound ix jy t1 t2 zx zy hix_lt hjy_lt hzx_edges hzy_edges hmem rfl
        rw [← hdist_xy_shift] at hgt
        exact ne_of_gt_r hgt
      · have hji : jy ≤ ix := by
          by_cases h : ix < jy
          · exact absurd (Or.inl h) hord
          · omega
        have hne_swap : ¬ (jy = ix ∧ (-t1 < 0 ∨ (-t1 = 0 ∧ -t2 ≤ 0))) := by
          intro ⟨hji_eq, hneg⟩
          have hij_eq : ix = jy := hji_eq.symm
          have ht_or : t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0) :=
            Classical.byContradiction (fun hn => hord (Or.inr ⟨hij_eq, hn⟩))
          have hnz_t : ¬ (t1 = 0 ∧ t2 = 0) := fun ⟨h1, h2⟩ => hsame_copy ⟨hij_eq, h1, h2⟩
          omega
        have hmem := requiredPairs_mem (rGap := cert.rGap) hjy_lt hix_lt hji hcol_same.symm
          ⟨by have := ht_box.1; have := ht_box.2.1; omega,
           by have := ht_box.1; have := ht_box.2.1; omega⟩
          ⟨by have := ht_box.2.2.1; have := ht_box.2.2.2; omega,
           by have := ht_box.2.2.1; have := ht_box.2.2.2; omega⟩
          hne_swap
        have hgt := sep_sound jy ix (-t1) (-t2) zy zx hjy_lt hix_lt hzy_edges hzx_edges hmem hcol_same.symm
        have hswap_dist : distSqR zy (addR2 zx (cert.matA.mulR (ofIntR (-t1), ofIntR (-t2)))) =
            distSqR zx (addR2 zy (cert.matA.mulR (ofIntR t1, ofIntR t2))) := by
          have hmneg : cert.matA.mulR (ofIntR (R := R) (-t1), ofIntR (-t2)) =
              negR2 (cert.matA.mulR (ofIntR t1, ofIntR t2)) := by
            simp only [Mat2Q.mulR, ofInt_neg_r, negR2, addR2, smulR2, neg_mul_r, neg_add_r]
          rw [hmneg]
          simp only [distSqR, addR2, negR2]
          have hc : ∀ a b s : R, (b - (a + -s)) * (b - (a + -s)) = (a - (b + s)) * (a - (b + s)) := by
            intro a b s
            have hneg : b - (a + -s) = -(a - (b + s)) := by
              simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
            rw [hneg, neg_mul_neg_r]
          rw [hc zx.1 zy.1 _, hc zx.2 zy.2 _]
        rw [hswap_dist, ← hdist_xy_shift] at hgt
        exact ne_of_gt_r hgt
    · -- Far periodic copy: ||t||_∞ > rGap
      have hsq_ge : (((cert.rGap + 1 : Nat) : Int)) * (((cert.rGap + 1 : Nat) : Int)) ≤ t1 * t1 + t2 * t2 := by
        have h1 : (cert.rGap : Int) + 1 ≤ t1 ∨ t1 ≤ -((cert.rGap : Int) + 1) ∨
            (cert.rGap : Int) + 1 ≤ t2 ∨ t2 ≤ -((cert.rGap : Int) + 1) := by omega
        have sq_mono : ∀ a b : Int, 0 ≤ a → a ≤ b → a * a ≤ b * b := fun a b ha hab =>
          Int.mul_le_mul hab hab ha (Int.le_trans ha hab)
        have hpos_r : (0 : Int) ≤ ((cert.rGap + 1 : Nat) : Int) := by omega
        rcases h1 with h | h | h | h
        · have hs := sq_mono _ _ hpos_r h; have := int_sq_nonneg t2; omega
        · have hs := sq_mono _ (-t1) hpos_r (by omega)
          have heq : (-t1) * (-t1) = t1 * t1 := Int.neg_mul_neg _ _
          have := int_sq_nonneg t2; omega
        · have hs := sq_mono _ _ hpos_r h; have := int_sq_nonneg t1; omega
        · have hs := sq_mono _ (-t2) hpos_r (by omega)
          have heq : (-t2) * (-t2) = t2 * t2 := Int.neg_mul_neg _ _
          have := int_sq_nonneg t1; omega
      have hsq_R : ofIntR (R := R) (((cert.rGap + 1 : Nat) : Int) * ((cert.rGap + 1 : Nat) : Int)) ≤
          ofIntR t1 * ofIntR t1 + ofIntR t2 * ofIntR t2 := by
        have := ofInt_le_r (R := R) hsq_ge
        simpa [ofInt_add_r, ofInt_mul_r] using this
      have hlam_nonneg : (0 : R) ≤ evalQ cert.lambdaMin := by
        have hg := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hGram).1 |>.1
        exact le_of_lt_r (by
          have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hlam_pos) hg
          rwa [evalQ_zero] at this)
      let uShift := cert.matA.mulR (ofIntR (R := R) t1, ofIntR t2)
      have hu_lb : evalQ (R := R) cert.lambdaMin *
          ofIntR (((cert.rGap + 1 : Nat) : Int) * ((cert.rGap + 1 : Nat) : Int)) ≤ normSqR uShift :=
        le_trans_r (mul_le_mul_of_nonneg_left_r hlam_nonneg hsq_R) (hgram_R (ofIntR t1) (ofIntR t2))
      let vDiff := subR2 zx zy
      have hv_ub : normSqR vDiff ≤ bSqR := by
        change distSqR zx zy ≤ bSqR
        have hsp_ij := (all_range_iff cert.sites.size _).mp
          ((all_range_iff cert.sites.size _).mp hSpans_all ix hix_lt) jy hjy_lt
        dsimp only at hsp_ij
        have hneq_col : ((cert.sites.getD ix ⟨Q2.zero, Q.zero, 0⟩).color !=
            (cert.sites.getD jy ⟨Q2.zero, Q.zero, 0⟩).color) = false := by
          rw [hcol_same, bne_self_eq_false]
        rw [if_neg (by rw [hneq_col]; simp)] at hsp_ij
        let ci := cert.cells.getD ix ⟨Q2.zero, #[]⟩
        let cj := cert.cells.getD jy ⟨Q2.zero, #[]⟩
        let ptsI := ci.origin :: ((List.range ci.edges.size).map fun k => (ci.edges.getD k ⟨Q2.zero, []⟩).v)
        let ptsJ := cj.origin :: ((List.range cj.edges.size).map fun k => (cj.edges.getD k ⟨Q2.zero, []⟩).v)
        have hspan_le : ∀ a ∈ ptsI, ∀ b ∈ ptsJ, distSqR (evalQ2 (R := R) a) (evalQ2 b) ≤ bSqR := by
          intro a ha b hb
          have hq := (all_list_iff ptsJ _).mp ((all_list_iff ptsI _).mp hsp_ij a ha) b hb
          have had := cell_pts_den ix hix_lt a ha
          have hbd := cell_pts_den jy hjy_lt b hb
          have hle := evalQ_le_of_le (R := R) (posDen_iff.mp (posDen_Q2_distSq had hbd))
            (posDen_iff.mp hd_ok.2.1) hq
          rwa [evalQ_distSq had hbd] at hle
        have hmem_x := cell_pts_mem ix hix_lt tx htx
        have hmem_y := cell_pts_mem jy hjy_lt ty hty
        rw [hzx_tri, hzy_tri]
        exact distSqR_conv3_pair_le αx βx γx αy βy γy _ _ _ _ _ _ bSqR
          hαx hβx hγx hsumx hαy hβy hγy hsumy
          (hspan_le _ hmem_x.1 _ hmem_y.1) (hspan_le _ hmem_x.1 _ hmem_y.2.1) (hspan_le _ hmem_x.1 _ hmem_y.2.2)
          (hspan_le _ hmem_x.2.1 _ hmem_y.1) (hspan_le _ hmem_x.2.1 _ hmem_y.2.1) (hspan_le _ hmem_x.2.1 _ hmem_y.2.2)
          (hspan_le _ hmem_x.2.2 _ hmem_y.1) (hspan_le _ hmem_x.2.2 _ hmem_y.2.1) (hspan_le _ hmem_x.2.2 _ hmem_y.2.2)
      have hd_nonneg : (0 : R) ≤ dSqR := by
        have := evalQ_le_of_le (R := R) (by decide) (posDen_iff.mp hd_ok.1) hd_ok.2.2.1
        rwa [evalQ_zero] at this
      have hrg := hRGap_all cColor hcColor_lt
      simp only [Bool.and_eq_true] at hrg
      let rG1 : Int := ((cert.rGap + 1 : Nat) : Int)
      let uGapSq := Q.mul cert.lambdaMin (Q.ofInt (rG1 * rG1))
      have huGap_den : Q.posDen uGapSq = true := posDen_mul hlam_pos (posDen_Q_ofInt _)
      have hpos_gap : bSqR + dSqR < evalQ cert.lambdaMin * ofIntR (rG1 * rG1) := by
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_add hd_ok.2.1 hd_ok.1))
          (posDen_iff.mp huGap_den) hrg.1
        rw [evalQ_add (posDen_iff.mp hd_ok.2.1) (posDen_iff.mp hd_ok.1),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt _)), evalQ_ofInt] at hlt
        exact hlt
      have hdisc_gap : ofIntR (R := R) 4 * bSqR * dSqR <
          (evalQ cert.lambdaMin * ofIntR (rG1 * rG1) - bSqR - dSqR) *
          (evalQ cert.lambdaMin * ofIntR (rG1 * rG1) - bSqR - dSqR) := by
        have h4d : Q.posDen (Q.mul (Q.ofInt 4) (Q.mul bSqQ dSqQ)) = true :=
          posDen_mul (by decide) (posDen_mul hd_ok.2.1 hd_ok.1)
        have hsd : Q.posDen (Q.sub (Q.sub uGapSq bSqQ) dSqQ) = true :=
          posDen_sub (posDen_sub huGap_den hd_ok.2.1) hd_ok.1
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp h4d) (posDen_iff.mp (posDen_mul hsd hsd)) hrg.2
        rw [evalQ_mul (by decide) (posDen_iff.mp (posDen_mul hd_ok.2.1 hd_ok.1)),
            evalQ_mul (posDen_iff.mp hd_ok.2.1) (posDen_iff.mp hd_ok.1), evalQ_ofInt,
            evalQ_mul (posDen_iff.mp hsd) (posDen_iff.mp hsd),
            evalQ_sub (posDen_iff.mp (posDen_sub huGap_den hd_ok.2.1)) (posDen_iff.mp hd_ok.1),
            evalQ_sub (posDen_iff.mp huGap_den) (posDen_iff.mp hd_ok.2.1),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt _)), evalQ_ofInt] at hlt
        rwa [mul_assoc_r (ofIntR 4)]
      have hgt_gap := normSq_sub_gt_of_bounds uShift vDiff
        (evalQ cert.lambdaMin * ofIntR (rG1 * rG1)) bSqR dSqR
        hu_lb hv_ub hd_nonneg hpos_gap hdisc_gap
      have hdist_eq_sub : distSqR x y = distSqR uShift vDiff := by
        rw [hdist_xy_shift, distSqR_comm]
        simp only [distSqR, uShift, vDiff, addR2, subR2]
        have hc : ∀ a b s : R, b + s - a = s - (a - b) := by
          intro a b s; simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
        rw [hc zx.1 zy.1 _, hc zx.2 zy.2 _]
      rw [hdist_eq_sub]
      exact ne_of_gt_r hgt_gap

end Soundness

end HadwigerNelson.PeriodicColoring
