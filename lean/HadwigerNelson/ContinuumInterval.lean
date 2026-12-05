/-
Pure-kernel Lean 4 formalization of interval-certified periodic non-convex cluster
Power-Diagrams over any Archimedean ordered field `R` (`ArchOrderedField R`, Mathlib-free).

Upgrades `PeriodicClusterCert` into `IntervalClusterCert` with rational bounds
`0 < dLo < dHi`:
  * Within-cluster pairs of last color `5` satisfy `distSq < dLo^2` (`diamDSqOf`),
    and colors `0..4` satisfy `distSq < 1`.
  * Across-cluster pairs (near `SepCert`s and far `rGap` bound) of color `5` satisfy
    `distSq > dHi^2`, and colors `0..4` satisfy `distSq > 1`.
  * Therefore, for EVERY `d : R` with `evalQ dLo < d` and `d < evalQ dHi`,
    `powerColoring icert.cert.base` simultaneously avoids distance `1` on colors `0..4`
    and distance `d` on color `5`.
  * Also proves `interval_chain_cover` and `continuum_coloring_of_chain` for a finite
    list of strictly overlapping open intervals `(dLo_r, dHi_r)` with `dLo_{r+1} < dHi_r`.

Zero `sorry`, zero custom axioms, zero `native_decide` / `Lean.ofReduceBool`.
-/

import HadwigerNelson.PeriodicClusterColoring

namespace HadwigerNelson.ContinuumInterval

open HadwigerNelson.PeriodicColoring
open HadwigerNelson.PeriodicClusterColoring

/-! ## Interval Cluster Certificates and Computable Verifier -/

structure IntervalClusterCert where
  cert : PeriodicClusterCert
  dLo : Q
  dHi : Q
  deriving Repr, BEq, DecidableEq

def diamDSqOf (icert : IntervalClusterCert) (c : Nat) : Q :=
  if c == 5 then Q.sq icert.dLo else Q.one

/-! ### Kernel-Fast `Nat`-Backed Arithmetic Helpers (Pure Kernel `decide`) -/

private def intAddFast (a b : Int) : Int :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Int.ofNat (x + y)
  | Int.negSucc x, Int.negSucc y => Int.negSucc (x + y + 1)
  | Int.ofNat x, Int.negSucc y =>
    if Nat.ble (y + 1) x then Int.ofNat (x - (y + 1)) else Int.negSucc (y - x)
  | Int.negSucc x, Int.ofNat y =>
    if Nat.ble (x + 1) y then Int.ofNat (y - (x + 1)) else Int.negSucc (x - y)

private def intNegFast : Int → Int
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (n + 1) => Int.negSucc n
  | Int.negSucc n => Int.ofNat (n + 1)

private def intSubFast (a b : Int) : Int := intAddFast a (intNegFast b)

private def intMulFast (a b : Int) : Int :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Int.ofNat (x * y)
  | Int.negSucc x, Int.negSucc y => Int.ofNat ((x + 1) * (y + 1))
  | Int.ofNat 0, Int.negSucc _ => Int.ofNat 0
  | Int.ofNat (x + 1), Int.negSucc y => Int.negSucc ((x + 1) * (y + 1) - 1)
  | Int.negSucc _, Int.ofNat 0 => Int.ofNat 0
  | Int.negSucc x, Int.ofNat (y + 1) => Int.negSucc ((x + 1) * (y + 1) - 1)

private def intMulNatFast (a : Int) (d : Nat) : Int :=
  match a, d with
  | _, 0 => Int.ofNat 0
  | Int.ofNat x, _ => Int.ofNat (x * d)
  | Int.negSucc x, d' + 1 => Int.negSucc ((x + 1) * (d' + 1) - 1)

private def intBleFast (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.ble x y
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc x, Int.negSucc y => Nat.ble y x

private def intBltFast (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.ble (x + 1) y
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc x, Int.negSucc y => Nat.ble (y + 1) x

private def intBeqFast (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.beq x y
  | Int.negSucc x, Int.negSucc y => Nat.beq x y
  | _, _ => false

private def qPosDenF (a : Q) : Bool := Nat.ble 1 a.den
private def qEqF (a b : Q) : Bool := intBeqFast (intMulNatFast a.num b.den) (intMulNatFast b.num a.den)
private def qLeF (a b : Q) : Bool := intBleFast (intMulNatFast a.num b.den) (intMulNatFast b.num a.den)
private def qLtF (a b : Q) : Bool := intBltFast (intMulNatFast a.num b.den) (intMulNatFast b.num a.den)
private def qNegF (a : Q) : Q := ⟨intNegFast a.num, a.den⟩

private def qAddF (a b : Q) : Q :=
  if Nat.beq a.den b.den then ⟨intAddFast a.num b.num, a.den⟩
  else ⟨intAddFast (intMulNatFast a.num b.den) (intMulNatFast b.num a.den), a.den * b.den⟩

private def qSubF (a b : Q) : Q := qAddF a (qNegF b)
private def qMulF (a b : Q) : Q := ⟨intMulFast a.num b.num, a.den * b.den⟩

private def q2PosDenF (a : Q2) : Bool := qPosDenF a.x && qPosDenF a.y
private def q2AddF (a b : Q2) : Q2 := ⟨qAddF a.x b.x, qAddF a.y b.y⟩
private def q2NegF (a : Q2) : Q2 := ⟨qNegF a.x, qNegF a.y⟩
private def q2SmulF (s : Q) (a : Q2) : Q2 := ⟨qMulF s a.x, qMulF s a.y⟩
private def q2DotF (a b : Q2) : Q := qAddF (qMulF a.x b.x) (qMulF a.y b.y)
private def q2NormSqF (a : Q2) : Q := qAddF (qMulF a.x a.x) (qMulF a.y a.y)
private def q2EqF (a b : Q2) : Bool := qEqF a.x b.x && qEqF a.y b.y
private def matMulQ2F (A : Mat2Q) (v : Q2) : Q2 := q2AddF (q2SmulF v.x A.c1) (q2SmulF v.y A.c2)

private def edgeHPF (cell : CellCert) (t : Nat) : Q2 × Q :=
  let m := cell.edges.size
  if Nat.beq m 0 then (Q2.zero, Q.zero)
  else
    let v0 := (cell.edges.getD (t % m) ⟨Q2.zero, []⟩).v
    let v1 := (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v
    let a : Q2 := ⟨qSubF v1.y v0.y, qNegF (qSubF v1.x v0.x)⟩
    (a, q2DotF a v0)

private def cellEdgeHPsF (cell : CellCert) : Array (Q2 × Q) :=
  (Array.range cell.edges.size).map fun t => edgeHPF cell t

private def qAbsDiffNum (x y : Q) : Nat :=
  match x.num, y.num with
  | Int.ofNat nx, Int.ofNat ny =>
    let p1 := nx * y.den; let p2 := ny * x.den
    if Nat.ble p1 p2 then p2 - p1 else p1 - p2
  | Int.ofNat nx, Int.negSucc ny =>
    nx * y.den + (ny + 1) * x.den
  | Int.negSucc nx, Int.ofNat ny =>
    (nx + 1) * y.den + ny * x.den
  | Int.negSucc nx, Int.negSucc ny =>
    let p1 := (nx + 1) * y.den; let p2 := (ny + 1) * x.den
    if Nat.ble p1 p2 then p2 - p1 else p1 - p2

def qDistSqLt (a b : Q2) (dSq : Q) : Bool :=
  match dSq.num with
  | Int.negSucc _ => false
  | Int.ofNat dn =>
    let dxn := qAbsDiffNum a.x b.x
    let dyn := qAbsDiffNum a.y b.y
    let dxd := a.x.den * b.x.den
    let dyd := a.y.den * b.y.den
    let dxd2 := dxd * dxd
    let dyd2 := dyd * dyd
    Nat.ble ((dxn * dxn * dyd2 + dyn * dyn * dxd2) * dSq.den + 1) (dn * dxd2 * dyd2)

def qDistSqLe (a b : Q2) (bSq : Q) : Bool :=
  match bSq.num with
  | Int.negSucc _ => false
  | Int.ofNat bn =>
    let dxn := qAbsDiffNum a.x b.x
    let dyn := qAbsDiffNum a.y b.y
    let dxd := a.x.den * b.x.den
    let dyd := a.y.den * b.y.den
    let dxd2 := dxd * dxd
    let dyd2 := dyd * dyd
    Nat.ble ((dxn * dxn * dyd2 + dyn * dyn * dxd2) * bSq.den) (bn * dxd2 * dyd2)

def checkListPairsLt : List Q2 → Q → Bool
  | [], _ => true
  | a :: rest, dSq => rest.all (fun b => qDistSqLt a b dSq) && checkListPairsLt rest dSq

def checkListPairsLe : List Q2 → Q → Bool
  | [], _ => true
  | a :: rest, bSq => rest.all (fun b => qDistSqLe a b bSq) && checkListPairsLe rest bSq

def checkIntervalClusterDiam (icert : IntervalClusterCert) (shiftedPts : Array (List Q2)) : Bool :=
  let cert := icert.cert
  let M := cert.base.sites.size
  (List.range M).all fun i =>
    let si := cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
    let mi := cert.clusterMeta.getD i ⟨0, 0, 0⟩
    let dSq := diamDSqOf icert si.color
    let ptsI := shiftedPts.getD i []
    checkListPairsLt ptsI dSq &&
    (List.range M).all fun j =>
      if i < j then
        let sj := cert.base.sites.getD j ⟨Q2.zero, Q.zero, 0⟩
        let mj := cert.clusterMeta.getD j ⟨0, 0, 0⟩
        if si.color == sj.color && mi.clusterId == mj.clusterId then
          let ptsJ := shiftedPts.getD j []
          ptsI.all fun a => ptsJ.all fun b => qDistSqLt a b dSq
        else true
      else true

def checkSpansHalfFast (cert : PeriodicCert) (rawPts : Array (List Q2)) : Bool :=
  let M := cert.sites.size
  (List.range M).all fun i =>
    let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
    let bSq := cert.bSpanSqByColor.getD si.color Q.zero
    let ptsI := rawPts.getD i []
    checkListPairsLe ptsI bSq &&
    (List.range M).all fun j =>
      if i < j then
        let sj := cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩
        if si.color == sj.color then
          let ptsJ := rawPts.getD j []
          ptsI.all fun a => ptsJ.all fun b => qDistSqLe a b bSq
        else true
      else true

def checkFarkasArrFast (hps : Array (Q2 × Q)) (terms : List (Nat × Q))
    (targetA : Q2) (targetB : Q) : Bool :=
  match terms with
  | [(i0, l0)] =>
    if Nat.ble (i0 + 1) hps.size && qPosDenF l0 && qLeF Q.zero l0 then
      let hp := hps.getD i0 (Q2.zero, Q.zero)
      q2EqF (q2SmulF l0 hp.1) targetA && qLeF (qMulF l0 hp.2) targetB
    else false
  | [(i0, l0), (i1, l1)] =>
    if Nat.ble (i0 + 1) hps.size && qPosDenF l0 && qLeF Q.zero l0 &&
       Nat.ble (i1 + 1) hps.size && qPosDenF l1 && qLeF Q.zero l1 then
      let hp0 := hps.getD i0 (Q2.zero, Q.zero)
      let hp1 := hps.getD i1 (Q2.zero, Q.zero)
      let sumA := q2AddF (q2SmulF l0 hp0.1) (q2SmulF l1 hp1.1)
      let sumB := qAddF (qMulF l0 hp0.2) (qMulF l1 hp1.2)
      q2EqF sumA targetA && qLeF sumB targetB
    else false
  | _ => checkFarkasArr hps terms targetA targetB

def checkClusterSepOneFast (cert : PeriodicClusterCert) (allHPs : Array (Array (Q2 × Q)))
    (i j : Nat) (t1 t2 : Int) (sep : SepCert) : Bool :=
  let okIdx := Nat.beq sep.i i && Nat.beq sep.j j && intBeqFast sep.t1 t1 && intBeqFast sep.t2 t2
  let okDen := q2PosDenF sep.n && qPosDenF sep.lVal && qPosDenF sep.uVal
  let hpsI := allHPs.getD i #[]
  let hpsJ := allHPs.getD j #[]
  let cColor := (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color
  let dSq := cert.base.dSqByColor.getD cColor Q.zero
  let okFI := checkFarkasArrFast hpsI sep.farkasI sep.n sep.lVal
  let atVec := matMulQ2F cert.base.matA (Q2.ofInt t1 t2)
  let rhsJ := qSubF (q2DotF sep.n atVec) sep.uVal
  let okFJ := checkFarkasArrFast hpsJ sep.farkasJ (q2NegF sep.n) rhsJ
  let nSq := q2NormSqF sep.n
  let delta := qSubF sep.uVal sep.lVal
  let okSep := qLtF sep.lVal sep.uVal && qLtF Q.zero nSq &&
    qLtF (qMulF dSq nSq) (qMulF delta delta)
  okIdx && okDen && okFI && okFJ && okSep

def checkClusterSepsSiteListFast (cert : PeriodicClusterCert) (allHPs : Array (Array (Q2 × Q))) :
    List (Nat × Nat × Int × Int) → List SepCert → Bool
  | [], [] => true
  | (i, j, t1, t2) :: reqs, sep :: seps =>
    checkClusterSepOneFast cert allHPs i j t1 t2 sep &&
      checkClusterSepsSiteListFast cert allHPs reqs seps
  | _, _ => false

def checkIntervalBounds (icert : IntervalClusterCert) : Bool :=
  let cert := icert.cert
  Q.posDen icert.dLo && Q.posDen icert.dHi &&
  Q.lt Q.zero icert.dLo && Q.lt icert.dLo icert.dHi &&
  (cert.base.k == 6) &&
  (List.range 5).all (fun c => Q.eq (cert.base.dSqByColor.getD c Q.zero) Q.one) &&
  Q.eq (cert.base.dSqByColor.getD 5 Q.zero) (Q.sq icert.dHi)

def verifyIntervalClusterCert (icert : IntervalClusterCert) : Bool :=
  let cert := icert.cert
  let M := cert.base.sites.size
  let rawPts := (Array.range M).map fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)
  let shiftedPts := (Array.range M).map fun i =>
    let pts := rawPts.getD i []
    let cm := cert.clusterMeta.getD i ⟨0, 0, 0⟩
    if cm.shift1 == 0 && cm.shift2 == 0 then pts
    else
      let sh := cert.base.matA.mulQ2 (Q2.ofInt cm.shift1 cm.shift2)
      pts.map (Q2.add · sh)
  let allHPs := (Array.range M).map fun i => cellEdgeHPsF (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)
  checkIntervalBounds icert &&
  checkClusterDims cert && checkAdet cert.base && checkDens cert.base &&
  decide (cert.base.rInner + cert.base.rNbr ≤ cert.base.rBox) && checkColorsSites cert.base &&
  checkGram cert.base && checkC0 cert.base && checkCorner cert.base &&
  checkDInner cert.base && checkRInner cert.base &&
  (List.range M).all (checkClusterCell cert.base) &&
  checkIntervalClusterDiam icert shiftedPts &&
  checkSpansHalfFast cert.base rawPts &&
  checkRGap cert.base &&
  (List.range M).all fun i =>
    checkClusterSepsSiteListFast cert allHPs (requiredClusterPairsForSite cert i) (cert.clusterSeps.getD i [])

theorem verifyIntervalClusterCert_k6 (icert : IntervalClusterCert)
    (hcert : verifyIntervalClusterCert icert = true) : icert.cert.base.k = 6 := by
  unfold verifyIntervalClusterCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true] at hcert
  have hb := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  unfold checkIntervalBounds at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.2

/-! ## Soundness Proof over Any `ArchOrderedField R` -/

section FieldHelpers

open scoped HadwigerNelson.PeriodicColoring

variable {R : Type u} [ArchOrderedField R]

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
private theorem add_zero_r (a : R) : a + 0 = a := by rw [add_comm_r, zero_add_r]
private theorem neg_add_self_r (a : R) : -a + a = 0 := by rw [add_comm_r, add_neg_r]
private theorem mul_one_r (a : R) : a * 1 = a := by rw [mul_comm_r, one_mul_r]
private theorem right_distrib_r (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_r, left_distrib_r, mul_comm_r c a, mul_comm_r c b]

private theorem add_left_cancel_r {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (-a + ·) h
  dsimp at h1
  rw [← add_assoc_r, ← add_assoc_r, neg_add_self_r, zero_add_r, zero_add_r] at h1
  exact h1

private theorem mul_zero_r (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← left_distrib_r, zero_add_r, add_zero_r]
  exact add_left_cancel_r h

private theorem zero_mul_r (a : R) : (0 : R) * a = 0 := by rw [mul_comm_r, mul_zero_r]

private theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel_r (a := a); rw [h, add_neg_r]

private theorem neg_neg_r (a : R) : -(-a) = a := (neg_eq_of_add_eq_zero (neg_add_self_r a)).symm

private theorem neg_add_r (a b : R) : -(a + b) = -a + -b := by
  symm; apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
    _ = 0 + 0 := by rw [add_neg_r, add_neg_r]
    _ = 0 := add_zero_r 0

private theorem neg_zero_r : -(0 : R) = 0 := (neg_eq_of_add_eq_zero (add_zero_r (0 : R))).symm
private theorem sub_self_r (a : R) : a - a = 0 := add_neg_r a
private theorem neg_sub_r (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg_r, neg_add_r, neg_neg_r, add_comm_r, ← sub_eq_add_neg_r]

private theorem mul_neg_r (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib_r, add_neg_r, mul_zero_r]
  exact neg_eq_of_add_eq_zero h

private theorem neg_mul_r (a b : R) : (-a) * b = -(a * b) := by rw [mul_comm_r, mul_neg_r, mul_comm_r]
private theorem neg_mul_neg_r (a b : R) : (-a) * (-b) = a * b := by rw [neg_mul_r, mul_neg_r, neg_neg_r]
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
  calc a + (b + -a) = b + (a + -a) := by ac_rfl
    _ = b := by rw [add_neg_r, add_zero_r]
private theorem sub_add_eq_sub_sub_r (a b c : R) : a - (b + c) = a - b - c := by
  rw [sub_eq_add_neg_r, neg_add_r, ← add_assoc_r, ← sub_eq_add_neg_r, ← sub_eq_add_neg_r]
private theorem sub_add_comm_r (a b c : R) : a - b + c = a + c - b := by
  rw [sub_eq_add_neg_r, sub_eq_add_neg_r]; ac_rfl
private theorem eq_of_add_neg_pair {a b t : R} (h : a = b + (t + -t)) : a = b := by
  rwa [add_neg_r, add_zero_r] at h

private theorem le_of_lt_r {a b : R} (h : a < b) : a ≤ b := ((lt_iff_r a b).mp h).1
private theorem not_le_of_lt_r {a b : R} (h : a < b) : ¬ b ≤ a := ((lt_iff_r a b).mp h).2
private theorem lt_irrefl_r (a : R) : ¬ a < a := fun h => not_le_of_lt_r h (le_refl_r a)
private theorem ne_of_lt_r {a b : R} (h : a < b) : a ≠ b := fun heq => by subst heq; exact lt_irrefl_r a h
private theorem ne_of_gt_r {a b : R} (h : a < b) : b ≠ a := fun heq => (ne_of_lt_r h) heq.symm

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
  rw [add_comm_r a c, add_comm_r b c]; exact add_le_add_left_r c h

private theorem add_le_add_r {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans_r (add_le_add_right_r hab c) (add_le_add_left_r b hcd)

private theorem add_lt_add_left_r {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_r]
  refine ⟨add_le_add_left_r c (le_of_lt_r h), fun hle => ?_⟩
  have h1 := add_le_add_left_r (-c) hle
  rw [← add_assoc_r, ← add_assoc_r, neg_add_self_r, zero_add_r, zero_add_r] at h1
  exact not_le_of_lt_r h h1

private theorem sub_nonneg_of_le_r {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right_r h (-a); rwa [add_neg_r] at h1

private theorem le_of_sub_nonneg_r {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right_r h a; rwa [zero_add_r, sub_add_cancel_r] at h1

private theorem sub_pos_of_lt_r {a b : R} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_right_r_aux h (-a); rwa [add_neg_r] at h1
where
  add_lt_add_right_r_aux {x y : R} (hxy : x < y) (c : R) : x + c < y + c := by
    rw [add_comm_r x c, add_comm_r y c]; exact add_lt_add_left_r hxy c

private theorem lt_of_sub_pos_r {a b : R} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_left_r h a
  rw [add_zero_r, add_comm_r a (b - a), sub_add_cancel_r] at h1; exact h1

private theorem neg_le_neg_r {a b : R} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg_r
  rw [sub_eq_add_neg_r, neg_neg_r, add_comm_r, ← sub_eq_add_neg_r]
  exact sub_nonneg_of_le_r h

private theorem neg_nonneg_of_nonpos_r {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have := neg_le_neg_r h; rwa [neg_zero_r] at this

private theorem nonpos_of_neg_nonneg_r {a : R} (h : 0 ≤ -a) : a ≤ 0 := by
  have := neg_le_neg_r h; rwa [neg_zero_r, neg_neg_r] at this

private theorem mul_nonneg_r {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases lt_or_eq_of_le_r ha with
  | inl ha_pos =>
    cases lt_or_eq_of_le_r hb with
    | inl hb_pos => exact le_of_lt_r (mul_pos_r ha_pos hb_pos)
    | inr hb_zero => rw [← hb_zero, mul_zero_r]; exact le_refl_r 0
  | inr ha_zero => rw [← ha_zero, zero_mul_r]; exact le_refl_r 0

private theorem mul_le_mul_of_nonneg_left_r {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  apply le_of_sub_nonneg_r; rw [← left_distrib_sub]; exact mul_nonneg_r hc (sub_nonneg_of_le_r hab)

private theorem mul_le_mul_of_nonneg_right_r {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm_r a c, mul_comm_r b c]; exact mul_le_mul_of_nonneg_left_r hc hab

private theorem mul_lt_mul_of_pos_left_r {a b c : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  apply lt_of_sub_pos_r; rw [← left_distrib_sub]; exact mul_pos_r hc (sub_pos_of_lt_r hab)

private theorem mul_lt_mul_of_pos_right_r {a b c : R} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm_r a c, mul_comm_r b c]; exact mul_lt_mul_of_pos_left_r hc hab

private theorem sq_lt_sq_of_pos_r {a b : R} (ha : 0 < a) (hab : a < b) : a * a < b * b :=
  lt_trans_r (mul_lt_mul_of_pos_left_r ha hab)
    (mul_lt_mul_of_pos_right_r (lt_trans_r ha hab) hab)

private theorem sq_nonneg_r (a : R) : 0 ≤ a * a := by
  cases le_total_r 0 a with
  | inl h => exact mul_nonneg_r h h
  | inr h =>
    have hneg := neg_nonneg_of_nonpos_r h
    rw [← neg_mul_neg_r]; exact mul_nonneg_r hneg hneg

private theorem inv_pos_r {a : R} (ha : 0 < a) : 0 < invR a := by
  cases lt_or_ge_r 0 (invR a) with
  | inl hpos => exact hpos
  | inr hnonpos =>
    exfalso
    have hneg : 0 ≤ -invR a := neg_nonneg_of_nonpos_r hnonpos
    have hmul : 0 ≤ a * (-invR a) := mul_nonneg_r (le_of_lt_r ha) hneg
    rw [mul_neg_r, mul_inv_cancel_r a (ne_of_gt_r ha)] at hmul
    exact not_le_of_lt_r zero_lt_one_r (nonpos_of_neg_nonneg_r hmul)

private theorem mul_inv_cancel_left_r {a : R} (ha : a ≠ 0) : invR a * a = 1 := by
  rw [mul_comm_r, mul_inv_cancel_r a ha]

private theorem ofInt_pos_natSucc (n : Nat) : 0 < ofIntR (R := R) (Int.ofNat (n + 1)) := by
  induction n with
  | zero =>
    change 0 < ofIntR (R := R) 1; rw [ofInt_one_r]; exact zero_lt_one_r
  | succ k ih =>
    have hstep : Int.ofNat (k + 2) = Int.ofNat (k + 1) + 1 := rfl
    change 0 < ofIntR (R := R) (Int.ofNat (k + 2))
    rw [hstep, ofInt_add_r, ofInt_one_r]
    have hadd := add_lt_add_left_r (zero_lt_one_r (R := R)) (ofIntR (R := R) (Int.ofNat (k + 1)))
    rw [add_zero_r] at hadd; exact lt_trans_r ih hadd

private theorem ofInt_pos_r {n : Int} (hn : 0 < n) : 0 < ofIntR (R := R) n := by
  cases n with
  | ofNat k => cases k with | zero => contradiction | succ m => exact ofInt_pos_natSucc m
  | negSucc _ => contradiction

private theorem ofInt_nonneg_r {n : Int} (hn : 0 ≤ n) : 0 ≤ ofIntR (R := R) n := by
  if hpos : 0 < n then
    exact le_of_lt_r (ofInt_pos_r hpos)
  else
    have hz : n = 0 := by omega
    rw [hz, ofInt_zero_r]
    exact le_refl_r 0

private theorem ofInt_le_r {m n : Int} (h : m ≤ n) : ofIntR (R := R) m ≤ ofIntR (R := R) n := by
  apply le_of_sub_nonneg_r; rw [sub_eq_add_neg_r, ← ofInt_neg_r, ← ofInt_add_r]
  exact ofInt_nonneg_r (by omega)

private theorem ofInt_lt_r {m n : Int} (h : m < n) : ofIntR (R := R) m < ofIntR (R := R) n := by
  apply lt_of_sub_pos_r; rw [sub_eq_add_neg_r, ← ofInt_neg_r, ← ofInt_add_r]
  exact ofInt_pos_r (by omega)

private theorem posDen_iff {q : Q} : Q.posDen q = true ↔ 0 < q.den := by simp [Q.posDen]
private theorem den_pos_add {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (Q.add a b).den := by
  unfold Q.add; split; exact ha; exact Nat.mul_pos ha hb
private theorem den_pos_neg {a : Q} (ha : 0 < a.den) : 0 < (Q.neg a).den := ha
private theorem den_pos_sub {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (Q.sub a b).den :=
  den_pos_add ha (den_pos_neg hb)
private theorem den_pos_mul {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (Q.mul a b).den :=
  Nat.mul_pos ha hb
private theorem den_pos_inv (a : Q) : 0 < (Q.inv a).den := by
  unfold Q.inv
  cases a.num with
  | ofNat n => cases n with | zero => exact Nat.zero_lt_one | succ k => exact Nat.succ_pos k
  | negSucc k => exact Nat.succ_pos k
private theorem den_pos_div {a b : Q} (ha : 0 < a.den) : 0 < (Q.div a b).den :=
  den_pos_mul ha (den_pos_inv b)

private theorem posDen_add {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true) :
    Q.posDen (Q.add a b) = true := posDen_iff.mpr (den_pos_add (posDen_iff.mp ha) (posDen_iff.mp hb))
private theorem posDen_neg {a : Q} (ha : Q.posDen a = true) : Q.posDen (Q.neg a) = true := ha
private theorem posDen_sub {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true) :
    Q.posDen (Q.sub a b) = true := posDen_iff.mpr (den_pos_sub (posDen_iff.mp ha) (posDen_iff.mp hb))
private theorem posDen_mul {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true) :
    Q.posDen (Q.mul a b) = true := posDen_iff.mpr (den_pos_mul (posDen_iff.mp ha) (posDen_iff.mp hb))
private theorem posDen_Q_ofInt (n : Int) : Q.posDen (Q.ofInt n) = true := by simp [Q.posDen, Q.ofInt]
private theorem posDen_Q2_ofInt (s1 s2 : Int) : Q2.posDen (Q2.ofInt s1 s2) = true := by
  simp [Q2.posDen, Q2.ofInt, Q.posDen, Q.ofInt]

private theorem posDen_Q2_add {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q2.posDen (Q2.add a b) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at *; exact ⟨posDen_add ha.1 hb.1, posDen_add ha.2 hb.2⟩
private theorem posDen_Q2_sub {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q2.posDen (Q2.sub a b) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at *; exact ⟨posDen_sub ha.1 hb.1, posDen_sub ha.2 hb.2⟩
private theorem posDen_Q2_smul {c : Q} {a : Q2} (hc : Q.posDen c = true) (ha : Q2.posDen a = true) :
    Q2.posDen (Q2.smul c a) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at *; exact ⟨posDen_mul hc ha.1, posDen_mul hc ha.2⟩
private theorem posDen_Q2_dot {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q.posDen (Q2.dot a b) = true := by
  simp only [Q2.posDen, Bool.and_eq_true] at ha hb
  exact posDen_add (posDen_mul ha.1 hb.1) (posDen_mul ha.2 hb.2)
private theorem posDen_Q2_normSq {a : Q2} (ha : Q2.posDen a = true) :
    Q.posDen (Q2.normSq a) = true := posDen_Q2_dot ha ha
private theorem posDen_Q2_distSq {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    Q.posDen (Q2.distSq a b) = true := posDen_Q2_normSq (posDen_Q2_sub ha hb)

private theorem ofNat_pos_in_R {d : Nat} (hd : 0 < d) : (0 : R) < ofIntR (d : Int) :=
  ofInt_pos_r (by omega)
private theorem ofNat_ne_zero_in_R {d : Nat} (hd : 0 < d) : ofIntR (R := R) (d : Int) ≠ 0 :=
  ne_of_gt_r (ofNat_pos_in_R hd)

private theorem evalQ_zero : evalQ (R := R) Q.zero = 0 := by
  change ofIntR (R := R) 0 * invR (ofIntR (1 : Int)) = 0
  rw [ofInt_zero_r, zero_mul_r]

private theorem evalQ_ofInt (n : Int) : evalQ (R := R) (Q.ofInt n) = ofIntR n := by
  change ofIntR (R := R) n * invR (ofIntR ((1 : Nat) : Int)) = ofIntR n
  have h1 : ofIntR (R := R) ((1 : Nat) : Int) = 1 := ofInt_one_r
  have hinv1 : invR (1 : R) = 1 := by
    have h := mul_inv_cancel_r (1 : R) (ne_of_gt_r zero_lt_one_r); rwa [one_mul_r] at h
  rw [h1, hinv1, mul_one_r]

private theorem evalQ_one : evalQ (R := R) Q.one = 1 := by
  change evalQ (R := R) (Q.ofInt 1) = 1
  rw [evalQ_ofInt, ofInt_one_r]

private theorem evalQ_neg (a : Q) : evalQ (R := R) (Q.neg a) = -(evalQ a) := by
  change ofIntR (R := R) (-a.num) * invR (ofIntR (a.den : Int)) = -(ofIntR a.num * invR (ofIntR (a.den : Int)))
  rw [ofInt_neg_r, neg_mul_r]

private theorem mul_den_evalQ {a : Q} (ha : 0 < a.den) :
    ofIntR (a.den : Int) * evalQ (R := R) a = ofIntR a.num := by
  change ofIntR (a.den : Int) * (ofIntR a.num * invR (ofIntR (a.den : Int))) = ofIntR a.num
  have hinv : invR (ofIntR (R := R) (a.den : Int)) * ofIntR (a.den : Int) = 1 :=
    mul_inv_cancel_left_r (ofNat_ne_zero_in_R ha)
  calc ofIntR (a.den : Int) * (ofIntR a.num * invR (ofIntR (a.den : Int)))
      = ofIntR a.num * (invR (ofIntR (a.den : Int)) * ofIntR (a.den : Int)) := by ac_rfl
    _ = ofIntR a.num := by rw [hinv, mul_one_r]

private theorem evalQ_eq_div {a : Q} {x : R}
    (ha : 0 < a.den) (h : ofIntR (a.den : Int) * x = ofIntR a.num) :
    evalQ (R := R) a = x := by
  have h1 := congrArg (invR (ofIntR (R := R) (a.den : Int)) * ·) h
  dsimp only at h1
  have hinv : invR (ofIntR (R := R) (a.den : Int)) * ofIntR (a.den : Int) = 1 :=
    mul_inv_cancel_left_r (ofNat_ne_zero_in_R ha)
  rw [← mul_assoc_r, hinv, one_mul_r] at h1
  change ofIntR (R := R) a.num * invR (ofIntR (a.den : Int)) = x
  rw [mul_comm_r, ← h1]

private theorem evalQ_add {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    evalQ (R := R) (Q.add a b) = evalQ a + evalQ b := by
  unfold Q.add
  split
  · next heq =>
    have hdeq : a.den = b.den := beq_iff_eq.mp heq
    apply evalQ_eq_div (a := ⟨a.num + b.num, a.den⟩) ha
    change ofIntR (R := R) (a.den : Int) * (evalQ a + evalQ b) = ofIntR (a.num + b.num)
    rw [left_distrib_r, mul_den_evalQ ha]
    have hdb : ofIntR (R := R) (a.den : Int) * evalQ b = ofIntR b.num := by rw [hdeq]; exact mul_den_evalQ hb
    rw [hdb, ofInt_add_r]
  · apply evalQ_eq_div (Nat.mul_pos ha hb)
    have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := by
      change Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den; rfl
    change ofIntR (R := R) ((a.den * b.den : Nat) : Int) * (evalQ a + evalQ b) =
        ofIntR (a.num * (b.den : Int) + b.num * (a.den : Int))
    rw [hcast, ofInt_mul_r, left_distrib_r]
    have t1 : (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a =
        ofIntR (a.num * (b.den : Int)) := by
      calc (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a
          = (ofIntR (a.den : Int) * evalQ a) * ofIntR (b.den : Int) := by ac_rfl
        _ = ofIntR a.num * ofIntR (b.den : Int) := by rw [mul_den_evalQ ha]
        _ = ofIntR (a.num * (b.den : Int)) := (ofInt_mul_r _ _).symm
    have t2 : (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b =
        ofIntR (b.num * (a.den : Int)) := by
      calc (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b
          = (ofIntR (b.den : Int) * evalQ b) * ofIntR (a.den : Int) := by ac_rfl
        _ = ofIntR b.num * ofIntR (a.den : Int) := by rw [mul_den_evalQ hb]
        _ = ofIntR (b.num * (a.den : Int)) := (ofInt_mul_r _ _).symm
    rw [t1, t2, ← ofInt_add_r]

private theorem evalQ_sub {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    evalQ (R := R) (Q.sub a b) = evalQ a - evalQ b := by
  rw [Q.sub, evalQ_add ha (den_pos_neg hb), evalQ_neg]; rfl

private theorem evalQ_mul {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    evalQ (R := R) (Q.mul a b) = evalQ a * evalQ b := by
  apply evalQ_eq_div (Nat.mul_pos ha hb)
  have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := by
    change Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den; rfl
  change ofIntR (R := R) ((a.den * b.den : Nat) : Int) * (evalQ a * evalQ b) = ofIntR (a.num * b.num)
  rw [hcast, ofInt_mul_r, ofInt_mul_r]
  calc (ofIntR (a.den : Int) * ofIntR (b.den : Int)) * (evalQ a * evalQ b)
      = (ofIntR (a.den : Int) * evalQ a) * (ofIntR (b.den : Int) * evalQ b) := by ac_rfl
    _ = ofIntR a.num * ofIntR b.num := by rw [mul_den_evalQ ha, mul_den_evalQ hb]

private theorem evalQ_sq {a : Q} (ha : 0 < a.den) :
    evalQ (R := R) (Q.sq a) = evalQ a * evalQ a :=
  evalQ_mul ha ha

private theorem evalQ_inv {a : Q} (ha : 0 < a.den) (hnz : a.num ≠ 0) :
    evalQ (R := R) (Q.inv a) = invR (evalQ a) := by
  have han : evalQ (R := R) a ≠ 0 := by
    intro heq
    have hmul := mul_den_evalQ (R := R) ha
    rw [heq, mul_zero_r] at hmul
    cases Int.lt_or_gt_of_ne hnz with
    | inl hlt => have := ofInt_lt_r (R := R) hlt; rw [ofInt_zero_r, ← hmul] at this; exact lt_irrefl_r (0 : R) this
    | inr hgt => have := ofInt_lt_r (R := R) hgt; rw [ofInt_zero_r, ← hmul] at this; exact lt_irrefl_r (0 : R) this
  apply evalQ_eq_div (den_pos_inv a)
  unfold Q.inv
  cases hnum : a.num with
  | ofNat n =>
    cases n with
    | zero => exfalso; exact hnz hnum
    | succ k =>
      dsimp only
      have hmul := mul_den_evalQ (R := R) ha; rw [hnum] at hmul
      calc ofIntR (R := R) (Int.ofNat (k + 1)) * invR (evalQ a)
          = (ofIntR (a.den : Int) * evalQ a) * invR (evalQ a) := by rw [← hmul]
        _ = ofIntR (a.den : Int) * (evalQ a * invR (evalQ a)) := by rw [mul_assoc_r]
        _ = ofIntR (a.den : Int) := by rw [mul_inv_cancel_r (evalQ a) han, mul_one_r]
  | negSucc k =>
    dsimp only
    have hmul := mul_den_evalQ (R := R) ha; rw [hnum] at hmul
    have hneg : Int.negSucc k = -Int.ofNat (k + 1) := rfl
    rw [hneg, ofInt_neg_r] at hmul
    have hpos : ofIntR (R := R) (Int.ofNat (k + 1)) = -(ofIntR (a.den : Int) * evalQ a) := by rw [hmul, neg_neg_r]
    calc ofIntR (R := R) (Int.ofNat (k + 1)) * invR (evalQ a)
        = (-(ofIntR (a.den : Int) * evalQ a)) * invR (evalQ a) := by rw [hpos]
      _ = -(ofIntR (a.den : Int) * (evalQ a * invR (evalQ a))) := by rw [neg_mul_r, mul_assoc_r]
      _ = -(ofIntR (a.den : Int)) := by rw [mul_inv_cancel_r (evalQ a) han, mul_one_r]
      _ = ofIntR (-(a.den : Int)) := (ofInt_neg_r _).symm

private theorem evalQ_div {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) (hnz : b.num ≠ 0) :
    evalQ (R := R) (Q.div a b) = evalQ a * invR (evalQ b) := by
  rw [Q.div, evalQ_mul ha (den_pos_inv b), evalQ_inv hb hnz]

private theorem evalQ_eq_of_eq {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) (h : Q.eq a b = true) :
    evalQ (R := R) a = evalQ b := by
  simp only [Q.eq, decide_eq_true_eq] at h
  have hR := congrArg (ofIntR (R := R)) h
  rw [ofInt_mul_r, ofInt_mul_r, ← mul_den_evalQ ha, ← mul_den_evalQ hb] at hR
  have hR2 : (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a =
      (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b := by
    calc (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ a
        = (ofIntR (a.den : Int) * evalQ a) * ofIntR (b.den : Int) := by ac_rfl
      _ = (ofIntR (b.den : Int) * evalQ b) * ofIntR (a.den : Int) := hR
      _ = (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * evalQ b := by ac_rfl
  have hd : (0 : R) < ofIntR (a.den : Int) * ofIntR (b.den : Int) :=
    mul_pos_r (ofNat_pos_in_R ha) (ofNat_pos_in_R hb)
  have hinv := congrArg (invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) * ·) hR2
  dsimp only at hinv
  have hcan : invR (ofIntR (R := R) (a.den : Int) * ofIntR (b.den : Int)) *
      (ofIntR (a.den : Int) * ofIntR (b.den : Int)) = 1 :=
    mul_inv_cancel_left_r (ne_of_gt_r hd)
  rw [← mul_assoc_r (invR _), hcan, one_mul_r, ← mul_assoc_r (invR _), hcan, one_mul_r] at hinv
  exact hinv

private theorem evalQ_le_of_le {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) (h : Q.le a b = true) :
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
  rw [← mul_assoc_r (invR _), hcan, one_mul_r, ← mul_assoc_r (invR _), hcan, one_mul_r] at hinv
  exact hinv

private theorem evalQ_lt_of_lt {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) (h : Q.lt a b = true) :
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
  rw [← mul_assoc_r (invR _), hcan, one_mul_r, ← mul_assoc_r (invR _), hcan, one_mul_r] at hinv
  exact hinv

private theorem distSqR_comm (a b : R × R) : distSqR a b = distSqR b a := by
  simp only [distSqR]
  change (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2) =
         (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)
  rw [← neg_sub_r b.1 a.1, ← neg_sub_r b.2 a.2, neg_mul_neg_r, neg_mul_neg_r]

private theorem distSqR_self (a : R × R) : distSqR a a = 0 := by
  simp only [distSqR, sub_self_r, zero_mul_r, add_zero_r]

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
      evalQ_mul ha.1 hb.1, evalQ_mul ha.2 hb.2]; rfl

private theorem evalQ_det2 {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ (R := R) (Q2.det2 a b) = det2R (evalQ2 a) (evalQ2 b) := by
  simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at ha hb
  rw [Q2.det2, evalQ_sub (den_pos_mul ha.1 hb.2) (den_pos_mul ha.2 hb.1),
      evalQ_mul ha.1 hb.2, evalQ_mul ha.2 hb.1]; rfl

private theorem evalQ_normSq {a : Q2} (ha : Q2.posDen a = true) :
    evalQ (R := R) (Q2.normSq a) = normSqR (evalQ2 a) := evalQ_dot ha ha

private theorem evalQ_distSq {a b : Q2} (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) :
    evalQ (R := R) (Q2.distSq a b) = distSqR (evalQ2 a) (evalQ2 b) := by
  rw [Q2.distSq, evalQ_normSq (posDen_Q2_sub ha hb), evalQ2_sub ha hb]; rfl

private theorem qDistSq_scale_eq (a b : Q2) (dSq : Q)
    (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) (hd : Q.posDen dSq = true) :
    let dxn := a.x.num * (b.x.den : Int) - b.x.num * (a.x.den : Int)
    let dxd := (a.x.den : Int) * (b.x.den : Int)
    let dyn := a.y.num * (b.y.den : Int) - b.y.num * (a.y.den : Int)
    let dyd := (a.y.den : Int) * (b.y.den : Int)
    let dxd2 := dxd * dxd
    let dyd2 := dyd * dyd
    let scale := ofIntR (R := R) ((dSq.den : Int) * dxd2 * dyd2)
    (0 : R) < scale ∧
    scale * distSqR (evalQ2 a) (evalQ2 b) =
      ofIntR ((dxn * dxn * dyd2 + dyn * dyn * dxd2) * (dSq.den : Int)) ∧
    scale * evalQ dSq = ofIntR (dSq.num * dxd2 * dyd2) := by
  simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at ha hb hd
  intro dxn dxd dyn dyd dxd2 dyd2 scale
  have hdxd_pos : (0 : Int) < dxd := Int.mul_pos (Int.ofNat_pos.mpr ha.1) (Int.ofNat_pos.mpr hb.1)
  have hdyd_pos : (0 : Int) < dyd := Int.mul_pos (Int.ofNat_pos.mpr ha.2) (Int.ofNat_pos.mpr hb.2)
  have hdxd2_pos : (0 : Int) < dxd2 := Int.mul_pos hdxd_pos hdxd_pos
  have hdyd2_pos : (0 : Int) < dyd2 := Int.mul_pos hdyd_pos hdyd_pos
  have hsc_int : (0 : Int) < (dSq.den : Int) * dxd2 * dyd2 :=
    Int.mul_pos (Int.mul_pos (Int.ofNat_pos.mpr hd) hdxd2_pos) hdyd2_pos
  have hdx_mul : ofIntR (R := R) dxd * (evalQ a.x - evalQ b.x) = ofIntR dxn := by
    dsimp only [dxd, dxn]
    rw [ofInt_mul_r, left_distrib_sub]
    have t1 : (ofIntR (R := R) (a.x.den : Int) * ofIntR (b.x.den : Int)) * evalQ a.x =
        ofIntR (a.x.num * (b.x.den : Int)) := by
      calc (ofIntR (R := R) (a.x.den : Int) * ofIntR (b.x.den : Int)) * evalQ a.x
          = (ofIntR (a.x.den : Int) * evalQ a.x) * ofIntR (b.x.den : Int) := by ac_rfl
        _ = ofIntR a.x.num * ofIntR (b.x.den : Int) := by rw [mul_den_evalQ ha.1]
        _ = ofIntR (a.x.num * (b.x.den : Int)) := (ofInt_mul_r _ _).symm
    have t2 : (ofIntR (R := R) (a.x.den : Int) * ofIntR (b.x.den : Int)) * evalQ b.x =
        ofIntR (b.x.num * (a.x.den : Int)) := by
      calc (ofIntR (R := R) (a.x.den : Int) * ofIntR (b.x.den : Int)) * evalQ b.x
          = (ofIntR (b.x.den : Int) * evalQ b.x) * ofIntR (a.x.den : Int) := by ac_rfl
        _ = ofIntR b.x.num * ofIntR (a.x.den : Int) := by rw [mul_den_evalQ hb.1]
        _ = ofIntR (b.x.num * (a.x.den : Int)) := (ofInt_mul_r _ _).symm
    rw [t1, t2, sub_eq_add_neg_r, ← ofInt_neg_r, ← ofInt_add_r]; rfl
  have hdy_mul : ofIntR (R := R) dyd * (evalQ a.y - evalQ b.y) = ofIntR dyn := by
    dsimp only [dyd, dyn]
    rw [ofInt_mul_r, left_distrib_sub]
    have t1 : (ofIntR (R := R) (a.y.den : Int) * ofIntR (b.y.den : Int)) * evalQ a.y =
        ofIntR (a.y.num * (b.y.den : Int)) := by
      calc (ofIntR (R := R) (a.y.den : Int) * ofIntR (b.y.den : Int)) * evalQ a.y
          = (ofIntR (a.y.den : Int) * evalQ a.y) * ofIntR (b.y.den : Int) := by ac_rfl
        _ = ofIntR a.y.num * ofIntR (b.y.den : Int) := by rw [mul_den_evalQ ha.2]
        _ = ofIntR (a.y.num * (b.y.den : Int)) := (ofInt_mul_r _ _).symm
    have t2 : (ofIntR (R := R) (a.y.den : Int) * ofIntR (b.y.den : Int)) * evalQ b.y =
        ofIntR (b.y.num * (a.y.den : Int)) := by
      calc (ofIntR (R := R) (a.y.den : Int) * ofIntR (b.y.den : Int)) * evalQ b.y
          = (ofIntR (b.y.den : Int) * evalQ b.y) * ofIntR (a.y.den : Int) := by ac_rfl
        _ = ofIntR b.y.num * ofIntR (a.y.den : Int) := by rw [mul_den_evalQ hb.2]
        _ = ofIntR (b.y.num * (a.y.den : Int)) := (ofInt_mul_r _ _).symm
    rw [t1, t2, sub_eq_add_neg_r, ← ofInt_neg_r, ← ofInt_add_r]; rfl
  refine ⟨ofInt_pos_r hsc_int, ?_, ?_⟩
  · have hdx2 : ofIntR (R := R) dxd2 * ((evalQ a.x - evalQ b.x) * (evalQ a.x - evalQ b.x)) =
        ofIntR (dxn * dxn) := by
      dsimp only [dxd2]; rw [ofInt_mul_r]
      calc (ofIntR (R := R) dxd * ofIntR dxd) * ((evalQ a.x - evalQ b.x) * (evalQ a.x - evalQ b.x))
          = (ofIntR dxd * (evalQ a.x - evalQ b.x)) * (ofIntR dxd * (evalQ a.x - evalQ b.x)) := by ac_rfl
        _ = ofIntR dxn * ofIntR dxn := by rw [hdx_mul]
        _ = ofIntR (dxn * dxn) := (ofInt_mul_r _ _).symm
    have hdy2 : ofIntR (R := R) dyd2 * ((evalQ a.y - evalQ b.y) * (evalQ a.y - evalQ b.y)) =
        ofIntR (dyn * dyn) := by
      dsimp only [dyd2]; rw [ofInt_mul_r]
      calc (ofIntR (R := R) dyd * ofIntR dyd) * ((evalQ a.y - evalQ b.y) * (evalQ a.y - evalQ b.y))
          = (ofIntR dyd * (evalQ a.y - evalQ b.y)) * (ofIntR dyd * (evalQ a.y - evalQ b.y)) := by ac_rfl
        _ = ofIntR dyn * ofIntR dyn := by rw [hdy_mul]
        _ = ofIntR (dyn * dyn) := (ofInt_mul_r _ _).symm
    dsimp only [scale, distSqR, evalQ2]
    rw [ofInt_mul_r, ofInt_mul_r, left_distrib_r]
    have t1 : (ofIntR (R := R) (dSq.den : Int) * ofIntR dxd2 * ofIntR dyd2) *
          ((evalQ a.x - evalQ b.x) * (evalQ a.x - evalQ b.x)) =
        ofIntR (dxn * dxn * dyd2 * (dSq.den : Int)) := by
      calc (ofIntR (R := R) (dSq.den : Int) * ofIntR dxd2 * ofIntR dyd2) *
              ((evalQ a.x - evalQ b.x) * (evalQ a.x - evalQ b.x))
          = (ofIntR dxd2 * ((evalQ a.x - evalQ b.x) * (evalQ a.x - evalQ b.x))) *
              ofIntR dyd2 * ofIntR (dSq.den : Int) := by ac_rfl
        _ = ofIntR (dxn * dxn) * ofIntR dyd2 * ofIntR (dSq.den : Int) := by rw [hdx2]
        _ = ofIntR (dxn * dxn * dyd2 * (dSq.den : Int)) := by rw [← ofInt_mul_r, ← ofInt_mul_r]
    have t2 : (ofIntR (R := R) (dSq.den : Int) * ofIntR dxd2 * ofIntR dyd2) *
          ((evalQ a.y - evalQ b.y) * (evalQ a.y - evalQ b.y)) =
        ofIntR (dyn * dyn * dxd2 * (dSq.den : Int)) := by
      calc (ofIntR (R := R) (dSq.den : Int) * ofIntR dxd2 * ofIntR dyd2) *
              ((evalQ a.y - evalQ b.y) * (evalQ a.y - evalQ b.y))
          = (ofIntR dyd2 * ((evalQ a.y - evalQ b.y) * (evalQ a.y - evalQ b.y))) *
              ofIntR dxd2 * ofIntR (dSq.den : Int) := by ac_rfl
        _ = ofIntR (dyn * dyn) * ofIntR dxd2 * ofIntR (dSq.den : Int) := by rw [hdy2]
        _ = ofIntR (dyn * dyn * dxd2 * (dSq.den : Int)) := by rw [← ofInt_mul_r, ← ofInt_mul_r]
    rw [t1, t2, ← ofInt_add_r, ← Int.add_mul]
  · dsimp only [scale]
    rw [ofInt_mul_r, ofInt_mul_r]
    calc (ofIntR (R := R) (dSq.den : Int) * ofIntR dxd2 * ofIntR dyd2) * evalQ dSq
        = (ofIntR (dSq.den : Int) * evalQ dSq) * ofIntR dxd2 * ofIntR dyd2 := by ac_rfl
      _ = ofIntR dSq.num * ofIntR dxd2 * ofIntR dyd2 := by rw [mul_den_evalQ hd]
      _ = ofIntR (dSq.num * dxd2 * dyd2) := by rw [← ofInt_mul_r, ← ofInt_mul_r]

private theorem int_sub_sq_comm (a b : Int) : (a - b) * (a - b) = (b - a) * (b - a) := by
  have h : a - b = -(b - a) := by omega
  rw [h, Int.neg_mul_neg]

private theorem qAbsDiffNum_sq (x y : Q) :
    ((qAbsDiffNum x y : Nat) : Int) * ((qAbsDiffNum x y : Nat) : Int) =
    (x.num * (y.den : Int) - y.num * (x.den : Int)) * (x.num * (y.den : Int) - y.num * (x.den : Int)) := by
  unfold qAbsDiffNum
  cases hx : x.num with
  | ofNat nx =>
    cases hy : y.num with
    | ofNat ny =>
      dsimp only
      split
      · next hble =>
        have hle : nx * y.den ≤ ny * x.den := Nat.ble_eq.mp hble
        rw [Int.ofNat_sub hle, int_sub_sq_comm]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul]
      · next hnot =>
        have hlt : ny * x.den ≤ nx * y.den := by
          have := mt Nat.ble_eq.mpr hnot; omega
        rw [Int.ofNat_sub hlt]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul]
    | negSucc ny =>
      dsimp only
      have heq : Int.ofNat nx * (y.den : Int) - Int.negSucc ny * (x.den : Int) =
          Int.ofNat (nx * y.den + (ny + 1) * x.den) := by
        rw [Int.negSucc_eq, Int.neg_mul]
        simp only [Int.ofNat_eq_coe, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_one]; omega
      rw [heq]; simp only [Int.ofNat_eq_coe]
  | negSucc nx =>
    cases hy : y.num with
    | ofNat ny =>
      dsimp only
      have heq : Int.negSucc nx * (y.den : Int) - Int.ofNat ny * (x.den : Int) =
          -Int.ofNat ((nx + 1) * y.den + ny * x.den) := by
        rw [Int.negSucc_eq, Int.neg_mul]
        simp only [Int.ofNat_eq_coe, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_one]; omega
      rw [heq, Int.neg_mul_neg]; simp only [Int.ofNat_eq_coe]
    | negSucc ny =>
      dsimp only
      have hsub : Int.negSucc nx * (y.den : Int) - Int.negSucc ny * (x.den : Int) =
          Int.ofNat ((ny + 1) * x.den) - Int.ofNat ((nx + 1) * y.den) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul, Int.neg_mul]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]; omega
      rw [hsub]
      split
      · next hble =>
        have hle : (nx + 1) * y.den ≤ (ny + 1) * x.den := Nat.ble_eq.mp hble
        rw [Int.ofNat_sub hle]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]
      · next hnot =>
        have hlt : (ny + 1) * x.den ≤ (nx + 1) * y.den := by
          have := mt Nat.ble_eq.mpr hnot; omega
        rw [Int.ofNat_sub hlt, int_sub_sq_comm]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]

private theorem evalQ_distSq_lt_of_qDistSqLt {a b : Q2} {dSq : Q}
    (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) (hd : Q.posDen dSq = true)
    (h : qDistSqLt a b dSq = true) :
    distSqR (evalQ2 (R := R) a) (evalQ2 b) < evalQ dSq := by
  unfold qDistSqLt at h; dsimp only at h
  cases hdn : dSq.num with
  | negSucc _ => rw [hdn] at h; simp at h
  | ofNat dn =>
    rw [hdn] at h; dsimp only at h
    have hnat : ((qAbsDiffNum a.x b.x * qAbsDiffNum a.x b.x * (a.y.den * b.y.den * (a.y.den * b.y.den)) +
        qAbsDiffNum a.y b.y * qAbsDiffNum a.y b.y * (a.x.den * b.x.den * (a.x.den * b.x.den))) * dSq.den + 1) ≤
        dn * (a.x.den * b.x.den * (a.x.den * b.x.den)) * (a.y.den * b.y.den * (a.y.den * b.y.den)) :=
      Nat.ble_eq.mp h
    have hcoe := Int.ofNat_le.mpr hnat
    simp only [Int.ofNat_add, Int.ofNat_mul, Int.ofNat_one] at hcoe
    have hint : ((qAbsDiffNum a.x b.x : Int) * (qAbsDiffNum a.x b.x : Int) *
          (((a.y.den : Int) * (b.y.den : Int)) * ((a.y.den : Int) * (b.y.den : Int))) +
        (qAbsDiffNum a.y b.y : Int) * (qAbsDiffNum a.y b.y : Int) *
          (((a.x.den : Int) * (b.x.den : Int)) * ((a.x.den : Int) * (b.x.den : Int)))) * (dSq.den : Int) <
        dSq.num * (((a.x.den : Int) * (b.x.den : Int)) * ((a.x.den : Int) * (b.x.den : Int))) *
          (((a.y.den : Int) * (b.y.den : Int)) * ((a.y.den : Int) * (b.y.den : Int))) := by
      rw [hdn]; exact Int.lt_of_add_one_le hcoe
    rw [qAbsDiffNum_sq a.x b.x, qAbsDiffNum_sq a.y b.y] at hint
    obtain ⟨hsc_pos, hlhs, hrhs⟩ := qDistSq_scale_eq (R := R) a b dSq ha hb hd
    have hlt := ofInt_lt_r (R := R) hint
    rw [← hlhs, ← hrhs] at hlt
    have hinv := mul_lt_mul_of_pos_left_r (inv_pos_r hsc_pos) hlt
    have hcan : invR (ofIntR (R := R) ((dSq.den : Int) * ((a.x.den : Int) * (b.x.den : Int) * ((a.x.den : Int) * (b.x.den : Int))) * ((a.y.den : Int) * (b.y.den : Int) * ((a.y.den : Int) * (b.y.den : Int))))) *
        ofIntR ((dSq.den : Int) * ((a.x.den : Int) * (b.x.den : Int) * ((a.x.den : Int) * (b.x.den : Int))) * ((a.y.den : Int) * (b.y.den : Int) * ((a.y.den : Int) * (b.y.den : Int)))) = 1 :=
      mul_inv_cancel_left_r (ne_of_gt_r hsc_pos)
    rw [← mul_assoc_r, ← mul_assoc_r, hcan, one_mul_r, one_mul_r] at hinv
    exact hinv

private theorem evalQ_distSq_le_of_qDistSqLe {a b : Q2} {bSq : Q}
    (ha : Q2.posDen a = true) (hb : Q2.posDen b = true) (hd : Q.posDen bSq = true)
    (h : qDistSqLe a b bSq = true) :
    distSqR (evalQ2 (R := R) a) (evalQ2 b) ≤ evalQ bSq := by
  unfold qDistSqLe at h; dsimp only at h
  cases hdn : bSq.num with
  | negSucc _ => rw [hdn] at h; simp at h
  | ofNat bn =>
    rw [hdn] at h; dsimp only at h
    have hnat : ((qAbsDiffNum a.x b.x * qAbsDiffNum a.x b.x * (a.y.den * b.y.den * (a.y.den * b.y.den)) +
        qAbsDiffNum a.y b.y * qAbsDiffNum a.y b.y * (a.x.den * b.x.den * (a.x.den * b.x.den))) * bSq.den) ≤
        bn * (a.x.den * b.x.den * (a.x.den * b.x.den)) * (a.y.den * b.y.den * (a.y.den * b.y.den)) :=
      Nat.ble_eq.mp h
    have hcoe := Int.ofNat_le.mpr hnat
    simp only [Int.ofNat_add, Int.ofNat_mul] at hcoe
    have hint : ((qAbsDiffNum a.x b.x : Int) * (qAbsDiffNum a.x b.x : Int) *
          (((a.y.den : Int) * (b.y.den : Int)) * ((a.y.den : Int) * (b.y.den : Int))) +
        (qAbsDiffNum a.y b.y : Int) * (qAbsDiffNum a.y b.y : Int) *
          (((a.x.den : Int) * (b.x.den : Int)) * ((a.x.den : Int) * (b.x.den : Int)))) * (bSq.den : Int) ≤
        bSq.num * (((a.x.den : Int) * (b.x.den : Int)) * ((a.x.den : Int) * (b.x.den : Int))) *
          (((a.y.den : Int) * (b.y.den : Int)) * ((a.y.den : Int) * (b.y.den : Int))) := by
      rw [hdn]; exact hcoe
    rw [qAbsDiffNum_sq a.x b.x, qAbsDiffNum_sq a.y b.y] at hint
    obtain ⟨hsc_pos, hlhs, hrhs⟩ := qDistSq_scale_eq (R := R) a b bSq ha hb hd
    have hle := ofInt_le_r (R := R) hint
    rw [← hlhs, ← hrhs] at hle
    have hinv := mul_le_mul_of_nonneg_left_r (le_of_lt_r (inv_pos_r hsc_pos)) hle
    have hcan : invR (ofIntR (R := R) ((bSq.den : Int) * ((a.x.den : Int) * (b.x.den : Int) * ((a.x.den : Int) * (b.x.den : Int))) * ((a.y.den : Int) * (b.y.den : Int) * ((a.y.den : Int) * (b.y.den : Int))))) *
        ofIntR ((bSq.den : Int) * ((a.x.den : Int) * (b.x.den : Int) * ((a.x.den : Int) * (b.x.den : Int))) * ((a.y.den : Int) * (b.y.den : Int) * ((a.y.den : Int) * (b.y.den : Int)))) = 1 :=
      mul_inv_cancel_left_r (ne_of_gt_r hsc_pos)
    rw [← mul_assoc_r, ← mul_assoc_r, hcan, one_mul_r, one_mul_r] at hinv
    exact hinv

private theorem checkListPairsLt_sound (pts : List Q2) (dSq : Q)
    (hd : Q.posDen dSq = true) (hd_pos : (0 : R) < evalQ dSq)
    (hpts : ∀ p ∈ pts, Q2.posDen p = true)
    (hchk : checkListPairsLt pts dSq = true) :
    ∀ a ∈ pts, ∀ b ∈ pts, distSqR (evalQ2 (R := R) a) (evalQ2 b) < evalQ dSq := by
  induction pts with
  | nil => intro a ha; cases ha
  | cons p rest ih =>
    unfold checkListPairsLt at hchk; simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    have hp_den := hpts p (by simp)
    have hrest_den : ∀ q ∈ rest, Q2.posDen q = true := fun q hq => hpts q (List.mem_cons_of_mem p hq)
    have ih_res := ih hrest_den hchk.2
    intro a ha b hb
    cases List.mem_cons.mp ha with
    | inl ha_eq =>
      subst ha_eq
      cases List.mem_cons.mp hb with
      | inl hb_eq => subst hb_eq; rw [distSqR_self]; exact hd_pos
      | inr hb_rest => exact evalQ_distSq_lt_of_qDistSqLt hp_den (hrest_den b hb_rest) hd (hchk.1 b hb_rest)
    | inr ha_rest =>
      cases List.mem_cons.mp hb with
      | inl hb_eq =>
        subst hb_eq; rw [distSqR_comm]
        exact evalQ_distSq_lt_of_qDistSqLt hp_den (hrest_den a ha_rest) hd (hchk.1 a ha_rest)
      | inr hb_rest => exact ih_res a ha_rest b hb_rest

private theorem checkListPairsLe_sound (pts : List Q2) (bSq : Q)
    (hd : Q.posDen bSq = true) (hd_nonneg : (0 : R) ≤ evalQ bSq)
    (hpts : ∀ p ∈ pts, Q2.posDen p = true)
    (hchk : checkListPairsLe pts bSq = true) :
    ∀ a ∈ pts, ∀ b ∈ pts, distSqR (evalQ2 (R := R) a) (evalQ2 b) ≤ evalQ bSq := by
  induction pts with
  | nil => intro a ha; cases ha
  | cons p rest ih =>
    unfold checkListPairsLe at hchk; simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    have hp_den := hpts p (by simp)
    have hrest_den : ∀ q ∈ rest, Q2.posDen q = true := fun q hq => hpts q (List.mem_cons_of_mem p hq)
    have ih_res := ih hrest_den hchk.2
    intro a ha b hb
    cases List.mem_cons.mp ha with
    | inl ha_eq =>
      subst ha_eq
      cases List.mem_cons.mp hb with
      | inl hb_eq => subst hb_eq; rw [distSqR_self]; exact hd_nonneg
      | inr hb_rest => exact evalQ_distSq_le_of_qDistSqLe hp_den (hrest_den b hb_rest) hd (hchk.1 b hb_rest)
    | inr ha_rest =>
      cases List.mem_cons.mp hb with
      | inl hb_eq =>
        subst hb_eq; rw [distSqR_comm]
        exact evalQ_distSq_le_of_qDistSqLe hp_den (hrest_den a ha_rest) hd (hchk.1 a ha_rest)
      | inr hb_rest => exact ih_res a ha_rest b hb_rest

private theorem sq_add_r (x y : R) : (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
  rw [left_distrib_r, right_distrib_r, right_distrib_r]; ac_rfl

private theorem sq_sub_r (x y : R) : (x - y) * (x - y) = (x * x + y * y) - (x * y + x * y) := by
  rw [sub_eq_add_neg_r, sq_add_r, neg_mul_neg_r, mul_neg_r, ← neg_add_r, ← sub_eq_add_neg_r]

private theorem two_mul_eq_add_self (x : R) : ofIntR (R := R) 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, ofInt_add_r, ofInt_one_r, right_distrib_r, one_mul_r]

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
  simp only [sub_eq_add_neg_r, neg_add_r, left_distrib_r]; ac_rfl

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
          ← hq, right_distrib_r, neg_add_r]; ac_rfl
    rw [hshift]; apply le_of_sub_nonneg_r; rw [conv2_1d_ident α β (u - q0) (v - q0) hsum]
    exact mul_nonneg_r (mul_nonneg_r hα hβ) (sq_nonneg_r ((u - q0) - (v - q0)))
  have hadd := add_le_add_r (coord a.1 b.1 q.1) (coord a.2 b.2 q.2)
  change distSqR (addR2 (smulR2 α a) (smulR2 β b)) q ≤ _
  simp only [distSqR, addR2, smulR2, left_distrib_r] at hadd ⊢
  calc ((α * a.1 + β * b.1 - q.1) * (α * a.1 + β * b.1 - q.1) +
        (α * a.2 + β * b.2 - q.2) * (α * a.2 + β * b.2 - q.2))
      ≤ (α * ((a.1 - q.1) * (a.1 - q.1)) + β * ((b.1 - q.1) * (b.1 - q.1))) +
        (α * ((a.2 - q.2) * (a.2 - q.2)) + β * ((b.2 - q.2) * (b.2 - q.2))) := hadd
    _ = (α * ((a.1 - q.1) * (a.1 - q.1)) + α * ((a.2 - q.2) * (a.2 - q.2))) +
        (β * ((b.1 - q.1) * (b.1 - q.1)) + β * ((b.2 - q.2) * (b.2 - q.2))) := by ac_rfl

private theorem distSqR_conv2_le_bound (α β : R) (a b q : R × R) (B : R)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1)
    (ha : distSqR a q ≤ B) (hb : distSqR b q ≤ B) :
    distSqR (addR2 (smulR2 α a) (smulR2 β b)) q ≤ B := by
  have h1 := distSqR_conv2_le α β a b q hα hβ hsum
  have h2 := add_le_add_r (mul_le_mul_of_nonneg_left_r hα ha) (mul_le_mul_of_nonneg_left_r hβ hb)
  rw [← right_distrib_r, hsum, one_mul_r] at h2; exact le_trans_r h1 h2

private theorem distSqR_unitSquare_le (v1 v2 q : R × R) (u1 u2 B : R)
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1)
    (h00 : distSqR (0, 0) q ≤ B) (h10 : distSqR v1 q ≤ B)
    (h01 : distSqR v2 q ≤ B) (h11 : distSqR (addR2 v1 v2) q ≤ B) :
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
  have heq : addR2 (smulR2 (1 - u1) pL) (smulR2 u1 pR) = addR2 (smulR2 u1 v1) (smulR2 u2 v2) := by
    have hc : ∀ x1 x2 : R,
        (1 - u1) * ((1 - u2) * 0 + u2 * x2) + u1 * ((1 - u2) * x1 + u2 * (x1 + x2)) = u1 * x1 + u2 * x2 := by
      intro x1 x2
      rw [mul_zero_r, zero_add_r, left_distrib_r u2 x1 x2,
          ← add_assoc_r ((1 - u2) * x1), ← right_distrib_r (1 - u2) u2 x1, hs2, one_mul_r,
          left_distrib_r u1 x1 (u2 * x2)]
      have hl : (1 - u1) * (u2 * x2) + u1 * (u2 * x2) = u2 * x2 := by rw [← right_distrib_r, hs1, one_mul_r]
      calc (1 - u1) * (u2 * x2) + (u1 * x1 + u1 * (u2 * x2))
          = u1 * x1 + ((1 - u1) * (u2 * x2) + u1 * (u2 * x2)) := by ac_rfl
        _ = u1 * x1 + u2 * x2 := by rw [hl]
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
    rw [sq_add_r (α * u + β * v) (γ * w), sq_add_r (α * u) (β * v), right_distrib_r (α * u) (β * v) (γ * w)]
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
  have hcomb : (α * β * (u * u) + α * γ * (u * u)) + (α * β * (v * v) + β * γ * (v * v)) +
      (α * γ * (w * w) + β * γ * (w * w)) =
      (α * (u * u) + -((α * α) * (u * u))) + (β * (v * v) + -((β * β) * (v * v))) +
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
          ← hq, right_distrib_r, right_distrib_r, neg_add_r, neg_add_r]; ac_rfl
    rw [hshift]; apply le_of_sub_nonneg_r; rw [conv3_1d_ident α β γ (u - q0) (v - q0) (w - q0) hsum]
    have t1 := mul_nonneg_r (mul_nonneg_r hα hβ) (sq_nonneg_r ((u - q0) - (v - q0)))
    have t2 := mul_nonneg_r (mul_nonneg_r hβ hγ) (sq_nonneg_r ((v - q0) - (w - q0)))
    have t3 := mul_nonneg_r (mul_nonneg_r hα hγ) (sq_nonneg_r ((u - q0) - (w - q0)))
    have t12 := add_le_add_r t1 t2; rw [add_zero_r] at t12
    have t123 := add_le_add_r t12 t3; rwa [add_zero_r] at t123
  have hadd := add_le_add_r (coord a.1 b.1 c.1 q.1) (coord a.2 b.2 c.2 q.2)
  change distSqR (addR2 (smulR2 α a) (addR2 (smulR2 β b) (smulR2 γ c))) q ≤ _
  simp only [distSqR, addR2, smulR2, left_distrib_r] at hadd ⊢
  calc ((α * a.1 + (β * b.1 + γ * c.1) - q.1) * (α * a.1 + (β * b.1 + γ * c.1) - q.1) +
        (α * a.2 + (β * b.2 + γ * c.2) - q.2) * (α * a.2 + (β * b.2 + γ * c.2) - q.2))
      ≤ (α * ((a.1 - q.1) * (a.1 - q.1)) + β * ((b.1 - q.1) * (b.1 - q.1)) + γ * ((c.1 - q.1) * (c.1 - q.1))) +
        (α * ((a.2 - q.2) * (a.2 - q.2)) + β * ((b.2 - q.2) * (b.2 - q.2)) + γ * ((c.2 - q.2) * (c.2 - q.2))) := hadd
    _ = (α * ((a.1 - q.1) * (a.1 - q.1)) + α * ((a.2 - q.2) * (a.2 - q.2))) +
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
  have hle : α * x + β * y + γ * z ≤ m := by
    have h1 := add_le_add_r (add_le_add_r (mul_le_mul_of_nonneg_left_r hα (le_trans_r hxm1 hm1m))
                                          (mul_le_mul_of_nonneg_left_r hβ (le_trans_r hym1 hm1m)))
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
  have bound1 : ∀ p : R × R, distSqR p a2 < B → distSqR p b2 < B → distSqR p c2 < B → distSqR p z2 < B := by
    intro p hpa hpb hpc
    rw [distSqR_comm] at hpa hpb hpc ⊢
    exact lt_of_le_of_lt_r (distSqR_conv3_le α2 β2 γ2 a2 b2 c2 p hα2 hβ2 hγ2 hs2)
      (conv3_weighted_lt hα2 hβ2 hγ2 hs2 hpa hpb hpc)
  exact lt_of_le_of_lt_r (distSqR_conv3_le α1 β1 γ1 a1 b1 c1 z2 hα1 hβ1 hγ1 hs1)
    (conv3_weighted_lt hα1 hβ1 hγ1 hs1 (bound1 a1 haa hab hac) (bound1 b1 hba hbb hbc) (bound1 c1 hca hcb hcc))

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
  have bound1 : ∀ p : R × R, distSqR p a2 ≤ B → distSqR p b2 ≤ B → distSqR p c2 ≤ B → distSqR p z2 ≤ B := by
    intro p hpa hpb hpc
    rw [distSqR_comm] at hpa hpb hpc ⊢
    exact le_trans_r (distSqR_conv3_le α2 β2 γ2 a2 b2 c2 p hα2 hβ2 hγ2 hs2)
      (conv3_weighted_le hα2 hβ2 hγ2 hs2 hpa hpb hpc)
  exact le_trans_r (distSqR_conv3_le α1 β1 γ1 a1 b1 c1 z2 hα1 hβ1 hγ1 hs1)
    (conv3_weighted_le hα1 hβ1 hγ1 hs1 (bound1 a1 haa hab hac) (bound1 b1 hba hbb hbc) (bound1 c1 hca hcb hcc))

private theorem addR2_conv3 (α β γ : R) (a b c s : R × R) (hsum : α + β + γ = 1) :
    addR2 (addR2 (smulR2 α a) (addR2 (smulR2 β b) (smulR2 γ c))) s =
    addR2 (smulR2 α (addR2 a s)) (addR2 (smulR2 β (addR2 b s)) (smulR2 γ (addR2 c s))) := by
  have hc : ∀ xa xb xc xs : R,
      (α * xa + (β * xb + γ * xc)) + xs = α * (xa + xs) + (β * (xb + xs) + γ * (xc + xs)) := by
    intro xa xb xc xs
    have hs : xs = (α + β + γ) * xs := by rw [hsum, one_mul_r]
    rw [left_distrib_r α xa xs, left_distrib_r β xb xs, left_distrib_r γ xc xs]
    calc (α * xa + (β * xb + γ * xc)) + xs
        = (α * xa + (β * xb + γ * xc)) + (α + β + γ) * xs := by rw [← hs]
      _ = (α * xa + (β * xb + γ * xc)) + ((α * xs + β * xs) + γ * xs) := by
            rw [right_distrib_r (α + β) γ xs, right_distrib_r α β xs]
      _ = (α * xa + α * xs) + ((β * xb + β * xs) + (γ * xc + γ * xs)) := by ac_rfl
  exact Prod.ext (hc a.1 b.1 c.1 s.1) (hc a.2 b.2 c.2 s.2)

private theorem mat2Q_mulR_sub (A : Mat2Q) (u v : R × R) :
    A.mulR (subR2 u v) = subR2 (A.mulR u) (A.mulR v) := by
  simp only [Mat2Q.mulR, subR2, addR2, smulR2]
  apply Prod.ext <;> (simp only [sub_eq_add_neg_r, right_distrib_r, neg_add_r, neg_mul_r]; ac_rfl)

private theorem mat2Q_mulR_add (A : Mat2Q) (u v : R × R) :
    A.mulR (addR2 u v) = addR2 (A.mulR u) (A.mulR v) := by
  simp only [Mat2Q.mulR, addR2, smulR2]
  apply Prod.ext <;> (dsimp; rw [right_distrib_r, right_distrib_r]; ac_rfl)

private theorem mat2Q_evalQ2_mulQ2 {A : Mat2Q} {u : Q2}
    (hA : A.posDen = true) (hu : Q2.posDen u = true) :
    evalQ2 (R := R) (A.mulQ2 u) = A.mulR (evalQ2 u) := by
  simp only [Mat2Q.posDen, Q2.posDen, Bool.and_eq_true] at hA hu
  have h1 : Q2.posDen (Q2.smul u.x A.c1) = true := posDen_Q2_smul hu.1 (by simp [Q2.posDen, hA.1])
  have h2 : Q2.posDen (Q2.smul u.y A.c2) = true := posDen_Q2_smul hu.2 (by simp [Q2.posDen, hA.2])
  rw [Mat2Q.mulQ2, evalQ2_add h1 h2,
      evalQ2_smul hu.1 (by simp [Q2.posDen, hA.1]),
      evalQ2_smul hu.2 (by simp [Q2.posDen, hA.2])]; rfl

private theorem mat2Q_mulR_mulInv (A : Mat2Q) (hA : A.posDen = true) (hdet : A.det.num ≠ 0) (x : R × R) :
    A.mulR (A.inv.mulR x) = x := by
  simp only [Mat2Q.posDen, Q2.posDen, Bool.and_eq_true, posDen_iff] at hA
  let d := A.det
  have hd_pos : 0 < d.den := den_pos_sub (den_pos_mul hA.1.1 hA.2.2) (den_pos_mul hA.1.2 hA.2.1)
  have hd_eval : evalQ (R := R) d = evalQ A.c1.x * evalQ A.c2.y - evalQ A.c1.y * evalQ A.c2.x := by
    change evalQ (Q2.det2 A.c1 A.c2) = _
    rw [evalQ_det2 (by simp [Q2.posDen, posDen_iff, hA.1]) (by simp [Q2.posDen, posDen_iff, hA.2])]; rfl
  have hd_ne : evalQ (R := R) d ≠ 0 := by
    intro heq
    have hmul := mul_den_evalQ (R := R) hd_pos; rw [heq, mul_zero_r] at hmul
    cases Int.lt_or_gt_of_ne hdet with
    | inl hlt => have := ofInt_lt_r (R := R) hlt; rw [ofInt_zero_r, ← hmul] at this; exact lt_irrefl_r (0 : R) this
    | inr hgt => have := ofInt_lt_r (R := R) hgt; rw [ofInt_zero_r, ← hmul] at this; exact lt_irrefl_r (0 : R) this
  let c11 := evalQ (R := R) A.c1.x; let c21 := evalQ (R := R) A.c1.y
  let c12 := evalQ (R := R) A.c2.x; let c22 := evalQ (R := R) A.c2.y
  let id := invR (evalQ (R := R) d)
  have hi11 : evalQ (R := R) A.inv.c1.x = c22 * id := evalQ_div hA.2.2 hd_pos hdet
  have hi21 : evalQ (R := R) A.inv.c1.y = (-c21) * id := by
    change evalQ (Q.div A.c1.y.neg A.det) = _
    rw [evalQ_div (den_pos_neg hA.1.2) hd_pos hdet, evalQ_neg]
  have hi12 : evalQ (R := R) A.inv.c2.x = (-c12) * id := by
    change evalQ (Q.div A.c2.x.neg A.det) = _
    rw [evalQ_div (den_pos_neg hA.2.1) hd_pos hdet, evalQ_neg]
  have hi22 : evalQ (R := R) A.inv.c2.y = c11 * id := evalQ_div hA.1.1 hd_pos hdet
  simp only [Mat2Q.mulR, addR2, smulR2, evalQ2]; rw [hi11, hi21, hi12, hi22]
  have hc1 : (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c11 +
             (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c12 = x.1 := by
    have hfact : (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c11 +
                 (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c12 =
                 id * ((c11 * c22 - c21 * c12) * x.1) := by
      simp only [sub_eq_add_neg_r, left_distrib_r, right_distrib_r, neg_add_r, mul_neg_r, neg_mul_r]
      have hcancel : -(x.2 * (c12 * id) * c11) + x.2 * (c11 * id) * c12 = 0 := by
        have heq : x.2 * (c11 * id) * c12 = x.2 * (c12 * id) * c11 := by ac_rfl
        rw [heq, neg_add_self_r]
      calc x.1 * (c22 * id) * c11 + -(x.2 * (c12 * id) * c11) + (-(x.1 * (c21 * id) * c12) + x.2 * (c11 * id) * c12)
          = (x.1 * (c22 * id) * c11 + -(x.1 * (c21 * id) * c12)) + (-(x.2 * (c12 * id) * c11) + x.2 * (c11 * id) * c12) := by ac_rfl
        _ = id * (c11 * c22 * x.1) + -(id * (c21 * c12 * x.1)) := by rw [hcancel, add_zero_r]; ac_rfl
    rw [hfact, ← hd_eval, ← mul_assoc_r, mul_inv_cancel_left_r hd_ne, one_mul_r]
  have hc2 : (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c21 +
             (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c22 = x.2 := by
    have hfact : (x.1 * (c22 * id) + x.2 * ((-c12) * id)) * c21 +
                 (x.1 * ((-c21) * id) + x.2 * (c11 * id)) * c22 =
                 id * ((c11 * c22 - c21 * c12) * x.2) := by
      simp only [sub_eq_add_neg_r, left_distrib_r, right_distrib_r, neg_add_r, mul_neg_r, neg_mul_r]
      have hcancel : x.1 * (c22 * id) * c21 + -(x.1 * (c21 * id) * c22) = 0 := by
        have heq : x.1 * (c22 * id) * c21 = x.1 * (c21 * id) * c22 := by ac_rfl
        rw [heq, add_neg_r]
      calc x.1 * (c22 * id) * c21 + -(x.2 * (c12 * id) * c21) + (-(x.1 * (c21 * id) * c22) + x.2 * (c11 * id) * c22)
          = (x.2 * (c11 * id) * c22 + -(x.2 * (c12 * id) * c21)) + (x.1 * (c22 * id) * c21 + -(x.1 * (c21 * id) * c22)) := by ac_rfl
        _ = id * (c11 * c22 * x.2) + -(id * (c21 * c12 * x.2)) := by rw [hcancel, add_zero_r]; ac_rfl
    rw [hfact, ← hd_eval, ← mul_assoc_r, mul_inv_cancel_left_r hd_ne, one_mul_r]
  exact Prod.ext hc1 hc2

end FieldHelpers

section Soundness

open scoped HadwigerNelson.PeriodicColoring

variable {R : Type u} [ArchOrderedField R]

private theorem all_range_iff (n : Nat) (p : Nat → Bool) :
    (List.range n).all p = true ↔ ∀ i, i < n → p i = true := by
  simp [List.all_eq_true, List.mem_range]

private theorem all_list_iff {α : Type _} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  simp [List.all_eq_true]

private theorem arr_map_range_getD {α : Type _} (n : Nat) (f : Nat → α) (d : α) {i : Nat} (hi : i < n) :
    ((Array.range n).map f).getD i d = f i := by
  simp [Array.getD, hi]

private theorem candList_mem (M rBox i : Nat) (s1 s2 : Int)
    (hi : i < M) (hs1 : -(rBox : Int) ≤ s1 ∧ s1 ≤ (rBox : Int))
    (hs2 : -(rBox : Int) ≤ s2 ∧ s2 ≤ (rBox : Int)) :
    (i, s1, s2) ∈ candList M rBox := by
  unfold candList; rw [List.mem_flatMap]; refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_flatMap]
  let a := (s1 + (rBox : Int)).toNat; let b := (s2 + (rBox : Int)).toNat
  have ha : (a : Int) - (rBox : Int) = s1 := by
    have : 0 ≤ s1 + (rBox : Int) := by omega
    dsimp [a]; omega
  have hb : (b : Int) - (rBox : Int) = s2 := by
    have : 0 ≤ s2 + (rBox : Int) := by omega
    dsimp [b]; omega
  refine ⟨a, List.mem_range.mpr (by dsimp [a]; omega), ?_⟩
  rw [List.mem_map]
  exact ⟨b, List.mem_range.mpr (by dsimp [b]; omega), by change (i, (a : Int) - (rBox : Int), (b : Int) - (rBox : Int)) = (i, s1, s2); rw [ha, hb]⟩

private theorem mem_candList {M rBox : Nat} {c : Nat × Int × Int}
    (hc : c ∈ candList M rBox) :
    c.1 < M ∧ -(rBox : Int) ≤ c.2.1 ∧ c.2.1 ≤ (rBox : Int) ∧
      -(rBox : Int) ≤ c.2.2 ∧ c.2.2 ≤ (rBox : Int) := by
  unfold candList at hc
  rw [List.mem_flatMap] at hc; obtain ⟨i, hi, hc⟩ := hc
  rw [List.mem_flatMap] at hc; obtain ⟨a, ha, hc⟩ := hc
  rw [List.mem_map] at hc; obtain ⟨b, hb, heq⟩ := hc
  rw [List.mem_range] at hi ha hb; rw [← heq]; dsimp only; omega

private theorem argminCand_mem (cert : PeriodicCert) (x0 : R × R)
    (all : List (Nat × Int × Int)) (best : Nat × Int × Int) (cs : List (Nat × Int × Int))
    (hb : best ∈ all) (hcs : ∀ c ∈ cs, c ∈ all) :
    argminCand cert x0 best cs ∈ all := by
  induction cs generalizing best with
  | nil => exact hb
  | cons c cs' ih =>
    unfold argminCand; split
    · exact ih c (hcs c (by simp)) (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    · exact ih best hb (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private theorem argminCand_le (cert : PeriodicCert) (x0 : R × R)
    (best : Nat × Int × Int) (cs : List (Nat × Int × Int)) :
    ∀ cand ∈ (best :: cs), candPowDist cert x0 (argminCand cert x0 best cs) ≤ candPowDist cert x0 cand := by
  induction cs generalizing best with
  | nil => intro cand hc; simp only [List.mem_singleton] at hc; subst hc; exact le_refl_r _
  | cons c0 cs' ih =>
    intro cand hc; unfold argminCand; split
    · next hlt =>
      have ih_c0 := ih c0
      cases List.mem_cons.mp hc with
      | inl heq => rw [heq]; exact le_trans_r (ih_c0 c0 (by simp)) (le_of_lt_r hlt)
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
    unfold winnerCand; rw [hlist]; dsimp only
    constructor
    · exact argminCand_mem cert x0 (c0 :: cs) c0 cs (by simp) (fun x hx => List.mem_cons_of_mem c0 hx)
    · intro c hc; exact argminCand_le cert x0 c0 cs c hc

private theorem farkasFold_sound {α : Type} (valid : α → Bool) (getHP : α → Q2 × Q)
    (terms : List (α × Q)) (targetA : Q2) (targetB : Q)
    (hgetDen : ∀ idx, valid idx = true → Q2.posDen (getHP idx).1 = true ∧ Q.posDen (getHP idx).2 = true)
    (hokEntries : (terms.all fun (idx, lam) => valid idx && Q.posDen lam && Q.le Q.zero lam) = true)
    (hres : let sums := terms.foldl (fun (acc : Q2 × Q) (term : α × Q) =>
              let hp := getHP term.1
              (Q2.add acc.1 (Q2.smul term.2 hp.1), Q.add acc.2 (Q.mul term.2 hp.2))) (Q2.zero, Q.zero)
            (Q2.eq sums.1 targetA && Q.le sums.2 targetB) = true)
    (htA : Q2.posDen targetA = true) (htB : Q.posDen targetB = true)
    (z : R × R)
    (hz : ∀ idx, valid idx = true → dotR (evalQ2 (getHP idx).1) z ≤ evalQ (getHP idx).2) :
    dotR (evalQ2 targetA) z ≤ evalQ targetB := by
  simp only [Bool.and_eq_true, Q2.eq] at hres
  obtain ⟨⟨hAx, hAy⟩, hBle⟩ := hres
  have hfold : ∀ (ts : List (α × Q)) (accA : Q2) (accB : Q),
      Q2.posDen accA = true → Q.posDen accB = true →
      (∀ p ∈ ts, valid p.1 = true ∧ Q.posDen p.2 = true ∧ Q.le Q.zero p.2 = true) →
      let res := ts.foldl (fun (acc : Q2 × Q) (term : α × Q) =>
        let hp := getHP term.1
        (Q2.add acc.1 (Q2.smul term.2 hp.1), Q.add acc.2 (Q.mul term.2 hp.2))) (accA, accB)
      Q2.posDen res.1 = true ∧ Q.posDen res.2 = true ∧
      dotR (evalQ2 res.1) z - evalQ res.2 ≤ dotR (evalQ2 accA) z - evalQ accB := by
    intro ts
    induction ts with
    | nil => intro accA accB hA hB _; exact ⟨hA, hB, le_refl_r _⟩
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
        simp only [dotR, addR2, smulR2, left_distrib_r, right_distrib_r, mul_assoc_r]; ac_rfl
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
      rw [heq]; apply le_of_sub_nonneg_r; rwa [sub_sub_cancel_r]
  have hterms_ok : ∀ p ∈ terms, valid p.1 = true ∧ Q.posDen p.2 = true ∧ Q.le Q.zero p.2 = true := by
    intro p hp; have := (all_list_iff terms _).mp hokEntries p hp
    simp only [Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨hsumADen, hsumBDen, hdiff⟩ := hfold terms Q2.zero Q.zero (by decide) (by decide) hterms_ok
  have hz0 : dotR (evalQ2 (R := R) Q2.zero) z - evalQ Q.zero = 0 := by
    change (evalQ Q.zero * z.1 + evalQ Q.zero * z.2) - evalQ Q.zero = 0
    simp only [evalQ_zero, zero_mul_r, add_zero_r, sub_self_r]
  rw [hz0] at hdiff
  have hdot_le := le_of_sub_nonneg_r (by have := neg_nonneg_of_nonpos_r hdiff; rwa [neg_sub_r] at this)
  have hsumA_eq : evalQ2 (R := R) (terms.foldl (fun (acc : Q2 × Q) (term : α × Q) =>
      let hp := getHP term.1
      (Q2.add acc.1 (Q2.smul term.2 hp.1), Q.add acc.2 (Q.mul term.2 hp.2))) (Q2.zero, Q.zero)).1 =
      evalQ2 targetA := by
    simp only [Q2.posDen, Bool.and_eq_true, posDen_iff] at hsumADen htA
    exact Prod.ext (evalQ_eq_of_eq hsumADen.1 htA.1 hAx) (evalQ_eq_of_eq hsumADen.2 htA.2 hAy)
  have hsumB_le := evalQ_le_of_le (R := R) (posDen_iff.mp hsumBDen) (posDen_iff.mp htB) hBle
  rw [← hsumA_eq]; exact le_trans_r hdot_le hsumB_le

private theorem farkasGenFast_sound {α : Type} (valid : α → Bool) (getHP : α → Q2 × Q)
    (terms : List (α × Q)) (targetA : Q2) (targetB : Q)
    (hgetDen : ∀ idx, valid idx = true → Q2.posDen (getHP idx).1 = true ∧ Q.posDen (getHP idx).2 = true)
    (hchk : checkFarkasGenFast valid getHP terms targetA targetB = true)
    (htA : Q2.posDen targetA = true) (htB : Q.posDen targetB = true)
    (z : R × R)
    (hz : ∀ idx, valid idx = true → dotR (evalQ2 (getHP idx).1) z ≤ evalQ (getHP idx).2) :
    dotR (evalQ2 targetA) z ≤ evalQ targetB := by
  unfold checkFarkasGenFast at hchk; dsimp at hchk
  have hok : (terms.all fun (idx, lam) => valid idx && Q.posDen lam && Q.le Q.zero lam) = true := by
    cases h : terms.all fun (idx, lam) => valid idx && Q.posDen lam && Q.le Q.zero lam
    · simp [h] at hchk
    · rfl
  rw [hok] at hchk; dsimp at hchk
  exact farkasFold_sound valid getHP terms targetA targetB hgetDen hok hchk htA htB z hz

private theorem q_add_zero (b : Q) : Q.add Q.zero b = b := by
  unfold Q.add Q.zero; dsimp only
  split
  · next heq =>
    have h1 : (1 : Nat) = b.den := beq_iff_eq.mp heq
    cases b with | mk num den => simp only at h1 ⊢; subst h1; simp
  · cases b with | mk num den => simp

private theorem q2_add_zero (b : Q2) : Q2.add Q2.zero b = b := by
  unfold Q2.add Q2.zero; dsimp only; rw [q_add_zero, q_add_zero]

private theorem natBeq_eq (x y : Nat) : Nat.beq x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq, beq_iff_eq]

private theorem natBlt_eq (x y : Nat) : Nat.ble (x + 1) y = decide (x < y) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]; omega

private theorem intNegFast_eq (a : Int) : intNegFast a = -a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem intAddFast_eq (a b : Int) : intAddFast a b = a + b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => rfl
    | negSucc y =>
      dsimp only [intAddFast]
      split
      · next h => rw [Nat.ble_eq] at h; simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
      · next h => simp only [Nat.ble_eq] at h; simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
  | negSucc x =>
    cases b with
    | ofNat y =>
      dsimp only [intAddFast]
      split
      · next h => rw [Nat.ble_eq] at h; simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
      · next h => simp only [Nat.ble_eq] at h; simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
    | negSucc y => rfl

private theorem intSubFast_eq (a b : Int) : intSubFast a b = a - b := by
  unfold intSubFast; rw [intAddFast_eq, intNegFast_eq]; rfl

private theorem intMulNatFast_eq (a : Int) (d : Nat) : intMulNatFast a d = a * (d : Int) := by
  cases a with
  | ofNat x =>
    cases d with
    | zero => simp [intMulNatFast]
    | succ d' => dsimp only [intMulNatFast]; exact (Int.ofNat_mul x (d' + 1)).symm
  | negSucc x =>
    cases d with
    | zero => simp [intMulNatFast]
    | succ d' =>
      simp only [intMulNatFast]
      have hpos : 1 ≤ (x + 1) * (d' + 1) := Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos d')
      have hsub : (↑((x + 1) * (d' + 1) - 1) : Int) + 1 = ↑((x + 1) * (d' + 1)) := by omega
      rw [Int.negSucc_eq, Int.negSucc_eq, hsub, Int.neg_mul]
      simp only [Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]

private theorem intMulFast_eq (a b : Int) : intMulFast a b = a * b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      cases x with
      | zero => simp [intMulFast]
      | succ x' => dsimp only [intMulFast]; exact (Int.ofNat_mul (x' + 1) y).symm
    | negSucc y =>
      cases x with
      | zero => simp [intMulFast]
      | succ x' =>
        simp only [intMulFast]
        have hpos : 1 ≤ (x' + 1) * (y + 1) := Nat.mul_pos (Nat.succ_pos x') (Nat.succ_pos y)
        have hsub : (↑((x' + 1) * (y + 1) - 1) : Int) + 1 = ↑((x' + 1) * (y + 1)) := by omega
        rw [Int.negSucc_eq, Int.negSucc_eq, hsub, Int.mul_neg]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]
  | negSucc x =>
    cases b with
    | ofNat y =>
      cases y with
      | zero => simp [intMulFast]
      | succ y' =>
        simp only [intMulFast]
        have hpos : 1 ≤ (x + 1) * (y' + 1) := Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos y')
        have hsub : (↑((x + 1) * (y' + 1) - 1) : Int) + 1 = ↑((x + 1) * (y' + 1)) := by omega
        rw [Int.negSucc_eq, Int.negSucc_eq, hsub, Int.neg_mul]
        simp only [Int.ofNat_eq_coe, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]
    | negSucc y =>
      simp only [intMulFast]
      rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]
      simp only [Int.ofNat_eq_coe, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_one]

private theorem intBleFast_eq (a b : Int) : intBleFast a b = decide (a ≤ b) := by
  cases a <;> cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [intBleFast, Nat.ble_eq] <;> omega

private theorem intBltFast_eq (a b : Int) : intBltFast a b = decide (a < b) := by
  cases a <;> cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [intBltFast, Nat.ble_eq] <;> omega

private theorem intBeqFast_eq (a b : Int) : intBeqFast a b = (a == b) := by
  cases a <;> cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [intBeqFast, Nat.beq_eq] <;> omega

private theorem qPosDenF_eq (a : Q) : qPosDenF a = Q.posDen a := by
  apply Bool.eq_iff_iff.mpr; simp [qPosDenF, Q.posDen, Nat.ble_eq]; omega

private theorem qEqF_eq (a b : Q) : qEqF a b = Q.eq a b := by
  unfold qEqF Q.eq; rw [intMulNatFast_eq, intMulNatFast_eq, intBeqFast_eq]
  apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]

private theorem qLeF_eq (a b : Q) : qLeF a b = Q.le a b := by
  unfold qLeF Q.le; rw [intMulNatFast_eq, intMulNatFast_eq, intBleFast_eq]

private theorem qLtF_eq (a b : Q) : qLtF a b = Q.lt a b := by
  unfold qLtF Q.lt; rw [intMulNatFast_eq, intMulNatFast_eq, intBltFast_eq]

private theorem qNegF_eq (a : Q) : qNegF a = Q.neg a := by
  unfold qNegF Q.neg; rw [intNegFast_eq]

private theorem qAddF_eq (a b : Q) : qAddF a b = Q.add a b := by
  unfold qAddF Q.add; simp only [natBeq_eq, intAddFast_eq, intMulNatFast_eq]

private theorem qSubF_eq (a b : Q) : qSubF a b = Q.sub a b := by
  unfold qSubF Q.sub; rw [qAddF_eq, qNegF_eq]

private theorem qMulF_eq (a b : Q) : qMulF a b = Q.mul a b := by
  unfold qMulF Q.mul; rw [intMulFast_eq]

private theorem q2PosDenF_eq (a : Q2) : q2PosDenF a = Q2.posDen a := by
  unfold q2PosDenF Q2.posDen; rw [qPosDenF_eq, qPosDenF_eq]

private theorem q2AddF_eq (a b : Q2) : q2AddF a b = Q2.add a b := by
  unfold q2AddF Q2.add; rw [qAddF_eq, qAddF_eq]

private theorem q2NegF_eq (a : Q2) : q2NegF a = Q2.neg a := by
  unfold q2NegF Q2.neg; rw [qNegF_eq, qNegF_eq]

private theorem q2SmulF_eq (s : Q) (a : Q2) : q2SmulF s a = Q2.smul s a := by
  unfold q2SmulF Q2.smul; rw [qMulF_eq, qMulF_eq]

private theorem q2DotF_eq (a b : Q2) : q2DotF a b = Q2.dot a b := by
  unfold q2DotF Q2.dot; rw [qAddF_eq, qMulF_eq, qMulF_eq]

private theorem q2NormSqF_eq (a : Q2) : q2NormSqF a = Q2.normSq a := by
  unfold q2NormSqF Q2.normSq Q2.dot; rw [qAddF_eq, qMulF_eq, qMulF_eq]

private theorem q2EqF_eq (a b : Q2) : q2EqF a b = Q2.eq a b := by
  unfold q2EqF Q2.eq; rw [qEqF_eq, qEqF_eq]

private theorem matMulQ2F_eq (A : Mat2Q) (v : Q2) : matMulQ2F A v = A.mulQ2 v := by
  unfold matMulQ2F Mat2Q.mulQ2; rw [q2AddF_eq, q2SmulF_eq, q2SmulF_eq]

private theorem edgeHPF_eq (cell : CellCert) (t : Nat) : edgeHPF cell t = edgeHP cell t := by
  unfold edgeHPF edgeHP; simp only [natBeq_eq, qSubF_eq, qNegF_eq, q2DotF_eq]

private theorem cellEdgeHPsF_eq (cell : CellCert) : cellEdgeHPsF cell = cellEdgeHPs cell := by
  unfold cellEdgeHPsF cellEdgeHPs
  congr 1; funext t; exact edgeHPF_eq cell t

private theorem checkFarkasArrFast_eq (hps : Array (Q2 × Q)) (terms : List (Nat × Q))
    (targetA : Q2) (targetB : Q) :
    checkFarkasArrFast hps terms targetA targetB = checkFarkasArr hps terms targetA targetB := by
  match terms with
  | [] => rfl
  | [(i0, l0)] =>
    unfold checkFarkasArrFast checkFarkasArr
    dsimp only
    simp only [natBlt_eq, qPosDenF_eq, qLeF_eq, q2EqF_eq, q2SmulF_eq, qMulF_eq,
               List.all_cons, List.all_nil, Bool.and_true, List.foldl_cons, List.foldl_nil,
               q2_add_zero, q_add_zero]
    by_cases hok : (decide (i0 < hps.size) && Q.posDen l0 && Q.le Q.zero l0) = true
    · simp [hok]
    · simp [hok]
  | [(i0, l0), (i1, l1)] =>
    unfold checkFarkasArrFast checkFarkasArr
    dsimp only
    simp only [natBlt_eq, qPosDenF_eq, qLeF_eq, q2EqF_eq, q2AddF_eq, q2SmulF_eq, qAddF_eq, qMulF_eq,
               List.all_cons, List.all_nil, Bool.and_true, List.foldl_cons, List.foldl_nil]
    rw [q2_add_zero, q_add_zero]
    split
    · next hok =>
      have hok' : (decide (i0 < hps.size) && Q.posDen l0 && Q.le Q.zero l0 &&
          (decide (i1 < hps.size) && Q.posDen l1 && Q.le Q.zero l1)) = true := by
        simpa [Bool.and_assoc] using hok
      simp [hok']
    · next hnot =>
      have hnot' : (decide (i0 < hps.size) && Q.posDen l0 && Q.le Q.zero l0 &&
          (decide (i1 < hps.size) && Q.posDen l1 && Q.le Q.zero l1)) = false := by
        cases h : decide (i0 < hps.size) && Q.posDen l0 && Q.le Q.zero l0 &&
            (decide (i1 < hps.size) && Q.posDen l1 && Q.le Q.zero l1)
        · rfl
        · exfalso; apply hnot; simpa [Bool.and_assoc] using h
      simp [hnot']
  | _ :: _ :: _ :: _ => rfl

private theorem farkasArr_sound (hps : Array (Q2 × Q)) (terms : List (Nat × Q))
    (targetA : Q2) (targetB : Q)
    (hgetDen : ∀ idx < hps.size, Q2.posDen (hps.getD idx (Q2.zero, Q.zero)).1 = true ∧
                                 Q.posDen (hps.getD idx (Q2.zero, Q.zero)).2 = true)
    (hchk : checkFarkasArr hps terms targetA targetB = true)
    (htA : Q2.posDen targetA = true) (htB : Q.posDen targetB = true)
    (z : R × R)
    (hz : ∀ idx < hps.size, dotR (evalQ2 (hps.getD idx (Q2.zero, Q.zero)).1) z ≤
                             evalQ (hps.getD idx (Q2.zero, Q.zero)).2) :
    dotR (evalQ2 targetA) z ≤ evalQ targetB := by
  unfold checkFarkasArr at hchk; dsimp at hchk
  have hok : (terms.all fun (idx, lam) => decide (idx < hps.size) && Q.posDen lam && Q.le Q.zero lam) = true := by
    cases h : terms.all fun (idx, lam) => decide (idx < hps.size) && Q.posDen lam && Q.le Q.zero lam
    · simp [h] at hchk
    · rfl
  rw [hok] at hchk; dsimp at hchk
  exact farkasFold_sound (fun idx => decide (idx < hps.size))
    (fun idx => hps.getD idx (Q2.zero, Q.zero)) terms targetA targetB
    (fun idx hidx => hgetDen idx (decide_eq_true_eq.mp hidx))
    hok hchk htA htB z
    (fun idx hidx => hz idx (decide_eq_true_eq.mp hidx))

private theorem bisectorHP_posDen (cert : PeriodicCert)
    (hA : cert.matA.posDen = true)
    (hsites : ∀ i < cert.sites.size, Q2.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
                                     Q.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true)
    {i j : Nat} (hi : i < cert.sites.size) (hj : j < cert.sites.size) (s1 s2 : Int) :
    Q2.posDen (bisectorHP cert i (j, s1, s2)).1 = true ∧
    Q.posDen (bisectorHP cert i (j, s1, s2)).2 = true := by
  unfold bisectorHP; dsimp only
  have hsi := hsites i hi; have hsj := hsites j hj
  have hA1 : Q2.posDen cert.matA.c1 = true := (Bool.and_eq_true _ _).mp hA |>.1
  have hA2 : Q2.posDen cert.matA.c2 = true := (Bool.and_eq_true _ _).mp hA |>.2
  have hmat : Q2.posDen (cert.matA.mulQ2 (Q2.ofInt s1 s2)) = true :=
    posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt s1) hA1) (posDen_Q2_smul (posDen_Q_ofInt s2) hA2)
  have hpj : Q2.posDen (Q2.add (cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩).p (cert.matA.mulQ2 (Q2.ofInt s1 s2))) = true :=
    posDen_Q2_add hsj.1 hmat
  have ha := posDen_Q2_smul (by decide : Q.posDen (Q.ofInt 2) = true) (posDen_Q2_sub hpj hsi.1)
  exact ⟨ha, posDen_sub (posDen_sub (posDen_Q2_normSq hpj) hsj.2) (posDen_sub (posDen_Q2_normSq hsi.1) hsi.2)⟩

private theorem edgeHP_posDen (cell : CellCert)
    (hverts : ∀ t < cell.edges.size, Q2.posDen (cell.edges.getD t ⟨Q2.zero, []⟩).v = true)
    (t : Nat) : Q2.posDen (edgeHP cell t).1 = true ∧ Q.posDen (edgeHP cell t).2 = true := by
  unfold edgeHP; dsimp; split
  · decide
  · next hm =>
    have hm_pos : 0 < cell.edges.size := by
      cases h : cell.edges.size with | zero => simp [h] at hm | succ k => exact Nat.succ_pos k
    have hv0 := hverts (t % cell.edges.size) (Nat.mod_lt _ hm_pos)
    have hv1 := hverts ((t + 1) % cell.edges.size) (Nat.mod_lt _ hm_pos)
    simp only [Q2.posDen, Bool.and_eq_true] at hv0 hv1 ⊢
    have hax := posDen_sub hv1.2 hv0.2
    have hay := posDen_neg (posDen_sub hv1.1 hv0.1)
    exact ⟨⟨hax, hay⟩, posDen_add (posDen_mul hax hv0.1) (posDen_mul hay hv0.2)⟩

private theorem bisector_ineq_of_powDist_le (cert : PeriodicCert)
    (hA : cert.matA.posDen = true)
    (hsites : ∀ i < cert.sites.size, Q2.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
                                     Q.posDen (cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true)
    {i j : Nat} (hi : i < cert.sites.size) (hj : j < cert.sites.size) (s1 s2 : Int)
    (z : R × R)
    (hle : candPowDist cert z (i, 0, 0) ≤ candPowDist cert z (j, s1, s2)) :
    dotR (evalQ2 (bisectorHP cert i (j, s1, s2)).1) z ≤ evalQ (bisectorHP cert i (j, s1, s2)).2 := by
  let si := cert.sites.getD i ⟨Q2.zero, Q.zero, 0⟩
  let sj := cert.sites.getD j ⟨Q2.zero, Q.zero, 0⟩
  let piR : R × R := evalQ2 si.p; let wiR : R := evalQ si.w
  let qQ := Q2.add sj.p (cert.matA.mulQ2 (Q2.ofInt s1 s2))
  let qR : R × R := evalQ2 qQ; let wjR : R := evalQ sj.w
  have hsi := hsites i hi; have hsj := hsites j hj
  have hA1 : Q2.posDen cert.matA.c1 = true := (Bool.and_eq_true _ _).mp hA |>.1
  have hA2 : Q2.posDen cert.matA.c2 = true := (Bool.and_eq_true _ _).mp hA |>.2
  have hmul_den : Q2.posDen (cert.matA.mulQ2 (Q2.ofInt s1 s2)) = true :=
    posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt s1) hA1) (posDen_Q2_smul (posDen_Q_ofInt s2) hA2)
  have hqR_eq : qR = candCenter cert (j, s1, s2) := by
    simp only [qR, qQ, candCenter]
    rw [evalQ2_add hsj.1 hmul_den, mat2Q_evalQ2_mulQ2 hA (posDen_Q2_ofInt s1 s2)]
    simp only [evalQ2, Q2.ofInt, evalQ_ofInt]
  have hpiR_eq : piR = candCenter cert (i, 0, 0) := by
    simp only [piR, candCenter, Mat2Q.mulR, ofInt_zero_r, smulR2, zero_mul_r, addR2, add_zero_r]; rfl
  have hpow : distSqR z piR - wiR ≤ distSqR z qR - wjR := by
    change candPowDist cert z (i, 0, 0) ≤ candPowDist cert z (j, s1, s2) at hle
    unfold candPowDist at hle; rwa [← hpiR_eq, ← hqR_eq] at hle
  have hexp : ∀ p : R × R, distSqR z p = normSqR z + normSqR p - (dotR p z + dotR p z) := by
    intro p; rw [distSqR, sq_sub_r, sq_sub_r]; simp only [normSqR, dotR, sub_eq_add_neg_r, neg_add_r]; ac_rfl
  rw [hexp piR, hexp qR] at hpow
  have hsub := add_le_add_left_r (-(normSqR z)) hpow
  have hcancel : ∀ a b c : R, -(normSqR z) + ((normSqR z + a - b) - c) = a - b - c := by
    intro a b c; apply eq_of_add_neg_pair (t := normSqR z); simp only [sub_eq_add_neg_r]; ac_rfl
  have hsub' : normSqR piR - (dotR piR z + dotR piR z) - wiR ≤ normSqR qR - (dotR qR z + dotR qR z) - wjR := by
    rw [hcancel (normSqR piR) (dotR piR z + dotR piR z) wiR, hcancel (normSqR qR) (dotR qR z + dotR qR z) wjR] at hsub
    exact hsub
  have hrearr : (dotR qR z + dotR qR z) - (dotR piR z + dotR piR z) ≤ (normSqR qR - wjR) - (normSqR piR - wiR) := by
    apply le_of_sub_nonneg_r
    have h0 := sub_nonneg_of_le_r hsub'
    have heq : (normSqR qR - wjR - (normSqR piR - wiR)) - ((dotR qR z + dotR qR z) - (dotR piR z + dotR piR z)) =
        (normSqR qR - (dotR qR z + dotR qR z) - wjR) - (normSqR piR - (dotR piR z + dotR piR z) - wiR) := by
      simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
    rwa [heq]
  have hqDen : Q2.posDen qQ = true := posDen_Q2_add hsj.1 hmul_den
  have hlhs_eq : dotR (evalQ2 (R := R) (bisectorHP cert i (j, s1, s2)).1) z =
      (dotR qR z + dotR qR z) - (dotR piR z + dotR piR z) := by
    unfold bisectorHP; dsimp
    change dotR (evalQ2 (Q2.smul (Q.ofInt 2) (Q2.sub qQ si.p))) z = _
    rw [evalQ2_smul (by decide) (posDen_Q2_sub hqDen hsi.1), evalQ2_sub hqDen hsi.1, evalQ_ofInt]
    simp only [dotR, smulR2, subR2, two_mul_eq_add_self, left_distrib_r, right_distrib_r,
               sub_eq_add_neg_r, neg_add_r, mul_neg_r, neg_mul_r]; ac_rfl
  have hrhs_eq : evalQ (R := R) (bisectorHP cert i (j, s1, s2)).2 = (normSqR qR - wjR) - (normSqR piR - wiR) := by
    unfold bisectorHP; dsimp
    change evalQ (Q.sub (Q.sub (Q2.normSq qQ) sj.w) (Q.sub (Q2.normSq si.p) si.w)) = _
    have hnq := posDen_Q2_normSq hqDen; have hni := posDen_Q2_normSq hsi.1
    rw [evalQ_sub (posDen_iff.mp (posDen_sub hnq hsj.2)) (posDen_iff.mp (posDen_sub hni hsi.2)),
        evalQ_sub (posDen_iff.mp hnq) (posDen_iff.mp hsj.2),
        evalQ_sub (posDen_iff.mp hni) (posDen_iff.mp hsi.2),
        evalQ_normSq hqDen, evalQ_normSq hsi.1]
  rw [hlhs_eq, hrhs_eq]; exact hrearr

private theorem checkClusterSepsSiteListFast_mem (cert : PeriodicClusterCert) (allHPs : Array (Array (Q2 × Q)))
    (reqs : List (Nat × Nat × Int × Int)) (seps : List SepCert)
    (hchk : checkClusterSepsSiteListFast cert allHPs reqs seps = true)
    {i j : Nat} {t1 t2 : Int} (hmem : (i, j, t1, t2) ∈ reqs) :
    ∃ sep ∈ seps,
      sep.i = i ∧ sep.j = j ∧ sep.t1 = t1 ∧ sep.t2 = t2 ∧
      checkClusterSepOneFast cert allHPs i j t1 t2 sep = true := by
  induction reqs generalizing seps with
  | nil => cases hmem
  | cons r reqs' ih =>
    cases seps with
    | nil => simp [checkClusterSepsSiteListFast] at hchk
    | cons sep seps' =>
      unfold checkClusterSepsSiteListFast at hchk; simp only [Bool.and_eq_true] at hchk
      have h1 := hchk.1; have htail := hchk.2
      have h1' := h1
      unfold checkClusterSepOneFast at h1'
      simp only [natBeq_eq, intBeqFast_eq, Bool.and_eq_true] at h1'
      have hok_id := h1'.1.1.1.1
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        exact ⟨sep, by simp, beq_iff_eq.mp hok_id.1.1.1, beq_iff_eq.mp hok_id.1.1.2,
          beq_iff_eq.mp hok_id.1.2, beq_iff_eq.mp hok_id.2, h1⟩
      | inr hmem' =>
        obtain ⟨s, hs_mem, hs_eq⟩ := ih seps' htail hmem'
        exact ⟨s, List.mem_cons_of_mem sep hs_mem, hs_eq⟩

private theorem requiredClusterPairsForSite_mem {cert : PeriodicClusterCert}
    {i j : Nat} {t1 t2 : Int}
    (hj : j < cert.base.sites.size) (hij : i ≤ j)
    (hcol : (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color =
            (cert.base.sites.getD j ⟨Q2.zero, Q.zero, 0⟩).color)
    (ht1 : -(cert.base.rGap : Int) ≤ t1 ∧ t1 ≤ (cert.base.rGap : Int))
    (ht2 : -(cert.base.rGap : Int) ≤ t2 ∧ t2 ≤ (cert.base.rGap : Int))
    (hne : ¬ (i = j ∧ (t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0))))
    (hdiff : sameClusterDiff cert i j t1 t2 = false) :
    (i, j, t1, t2) ∈ requiredClusterPairsForSite cert i := by
  unfold requiredClusterPairsForSite; dsimp only
  rw [List.mem_flatMap]; refine ⟨j, List.mem_range.mpr hj, ?_⟩
  have hcond : (decide (i ≤ j) && ((cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color ==
      (cert.base.sites.getD j ⟨Q2.zero, Q.zero, 0⟩).color)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨hij, hcol⟩
  rw [if_pos hcond, List.mem_filterMap]
  let rGap := cert.base.rGap
  let a := (t1 + (rGap : Int)).toNat; let b := (t2 + (rGap : Int)).toNat
  have ha : (a : Int) - (rGap : Int) = t1 := by
    have : 0 ≤ t1 + (rGap : Int) := by omega
    dsimp [a]; omega
  have hb : (b : Int) - (rGap : Int) = t2 := by
    have : 0 ≤ t2 + (rGap : Int) := by omega
    dsimp [b]; omega
  refine ⟨(t1, t2), ?_, ?_⟩
  · rw [List.mem_flatMap]; refine ⟨a, List.mem_range.mpr (by dsimp [a]; omega), ?_⟩
    rw [List.mem_map]; exact ⟨b, List.mem_range.mpr (by dsimp [b]; omega), by rw [ha, hb]⟩
  · have hskip : (decide (i = j) && (decide (t1 < 0) || (decide (t1 = 0) && decide (t2 ≤ 0)))) = false := by
      simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
      intro hij'; constructor
      · intro h1; exact hne ⟨hij', Or.inl h1⟩
      · intro h0 h2; exact hne ⟨hij', Or.inr ⟨h0, h2⟩⟩
    have hfalse1 : ((i == j) && (decide (t1 < 0) || ((t1 == 0) && decide (t2 ≤ 0)))) = false := by
      simpa [beq_iff_eq] using hskip
    dsimp only; rw [if_neg (by simp [hfalse1, hdiff])]

private theorem orientR_eq_edgeHP (v0 v1 z : R × R) :
    let a : R × R := (v1.2 - v0.2, -(v1.1 - v0.1))
    let b : R := dotR a v0
    dotR a z ≤ b ↔ 0 ≤ orientR v0 v1 z := by
  intro a b
  have heq : orientR v0 v1 z = b - dotR a z := by
    simp only [orientR, det2R, subR2, dotR, a, b, sub_eq_add_neg_r, left_distrib_r, right_distrib_r,
               neg_add_r, mul_neg_r, neg_mul_r, neg_neg_r]; ac_rfl
  constructor
  · intro hle; rw [heq]; exact sub_nonneg_of_le_r hle
  · intro hge; rw [heq] at hge; exact le_of_sub_nonneg_r hge

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg]; exact Int.mul_nonneg hneg hneg

private theorem foldl_map_eq {α β γ : Type _} (xs : List α) (f : α → β) (g : γ → β → γ) (acc : γ) :
    xs.foldl (fun a x => g a (f x)) acc = (xs.map f).foldl g acc := by
  induction xs generalizing acc with | nil => rfl | cons x xs' ih => exact ih (g acc (f x))

private theorem list_foldl_Q2_add_posDen (xs : List Q2) (acc : Q2)
    (hacc : Q2.posDen acc = true) (hxs : ∀ x ∈ xs, Q2.posDen x = true) :
    Q2.posDen (xs.foldl Q2.add acc) = true := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs' ih =>
    exact ih _ (posDen_Q2_add hacc (hxs x (by simp))) (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem list_foldl_Q2_add_eval (xs : List Q2) (acc : Q2)
    (hacc : Q2.posDen acc = true) (hxs : ∀ x ∈ xs, Q2.posDen x = true) :
    evalQ2 (R := R) (xs.foldl Q2.add acc) = (xs.map evalQ2).foldl addR2 (evalQ2 acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.foldl, List.map]
    rw [ih _ (posDen_Q2_add hacc (hxs x (by simp))) (fun y hy => hxs y (List.mem_cons_of_mem x hy)),
        evalQ2_add hacc (hxs x (by simp))]

private theorem list_foldl_subR2 (xs : List (R × R)) (o acc : R × R) :
    (xs.map (fun v => subR2 v o)).foldl addR2 acc =
    subR2 (xs.foldl addR2 acc) (smulR2 (ofIntR (xs.length : Int)) o) := by
  have hacc_sub : ∀ (ys : List (R × R)) (a1 a2 b : R × R),
      (ys.foldl addR2 (addR2 a1 (subR2 b a2))) = subR2 (ys.foldl addR2 (addR2 a1 b)) a2 := by
    intro ys
    induction ys with
    | nil => intro a1 a2 b; simp only [List.foldl, addR2, subR2]; apply Prod.ext <;> (simp only [sub_eq_add_neg_r]; ac_rfl)
    | cons y ys' ihy =>
      intro a1 a2 b; simp only [List.foldl]
      have hl : addR2 (addR2 a1 b) y = addR2 (addR2 a1 y) b := by simp only [addR2]; apply Prod.ext <;> ac_rfl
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
    apply Prod.ext <;> (simp only [right_distrib_r, one_mul_r, sub_eq_add_neg_r, neg_add_r]; ac_rfl)

private theorem edgeHP_eval (cell : CellCert) (t : Nat) (hm : 0 < cell.edges.size)
    (hv0 : Q2.posDen (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v = true)
    (hv1 : Q2.posDen (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v = true) :
    evalQ2 (R := R) (edgeHP cell t).1 =
      ((evalQ2 (R := R) (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v).2 -
       (evalQ2 (R := R) (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v).2,
      -((evalQ2 (R := R) (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v).1 -
        (evalQ2 (R := R) (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v).1)) ∧
    evalQ (R := R) (edgeHP cell t).2 =
      dotR (evalQ2 (R := R) (edgeHP cell t).1) (evalQ2 (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v) := by
  unfold edgeHP
  have hm_nz : (cell.edges.size == 0) = false := by simp [Nat.ne_of_gt hm]
  rw [if_neg (by simp [hm_nz])]; dsimp only
  have hv0' := hv0; have hv1' := hv1
  simp only [Q2.posDen, Bool.and_eq_true] at hv0' hv1'
  have ha_den : Q2.posDen ⟨Q.sub (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.y
      (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.y,
      Q.neg (Q.sub (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v.x
      (cell.edges.getD (t % cell.edges.size) ⟨Q2.zero, []⟩).v.x)⟩ = true := by
    simp only [Q2.posDen, Bool.and_eq_true]
    exact ⟨posDen_sub hv1'.2 hv0'.2, posDen_neg (posDen_sub hv1'.1 hv0'.1)⟩
  refine ⟨Prod.ext (evalQ_sub (posDen_iff.mp hv1'.2) (posDen_iff.mp hv0'.2)) ?_, evalQ_dot ha_den hv0⟩
  dsimp only [evalQ2]; rw [evalQ_neg, evalQ_sub (posDen_iff.mp hv1'.1) (posDen_iff.mp hv0'.1)]

/-- Soundness theorem for `verifyIntervalClusterCert`: for every `d : R` in the open interval
    `(evalQ icert.dLo, evalQ icert.dHi)`, `powerColoring icert.cert.base` simultaneously avoids
    distance `1` on colors `0..4` and distance `d` on color `5`. -/
theorem interval_cluster_coloring_valid_of_cert (icert : IntervalClusterCert)
    [NeZero icert.cert.base.k]
    (hcert : verifyIntervalClusterCert icert = true)
    (R : Type u) [ArchOrderedField R] (d : R)
    (hdLo : evalQ icert.dLo < d) (hdHi : d < evalQ icert.dHi)
    (x y : R × R)
    (hsame : powerColoring icert.cert.base x = powerColoring icert.cert.base y) :
    distSqR x y ≠
      (if (powerColoring icert.cert.base x).1 = 5 then d * d else ArchOrderedField.one) := by
  let cert := icert.cert
  unfold verifyIntervalClusterCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hbounds := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hdims := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hAdet := hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hdens := hcert.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hrBox_ge : cert.base.rInner + cert.base.rNbr ≤ cert.base.rBox := hcert.1.1.1.1.1.1.1.1.1.1.1.2
  have hcol_sites := hcert.1.1.1.1.1.1.1.1.1.1.2
  have hGram := hcert.1.1.1.1.1.1.1.1.1.2
  have hC0 := hcert.1.1.1.1.1.1.1.1.2
  have hCorner := hcert.1.1.1.1.1.1.1.2
  have hDInner := hcert.1.1.1.1.1.1.2
  have hRInner := hcert.1.1.1.1.1.2
  have hCells_all := (all_range_iff cert.base.sites.size _).mp hcert.1.1.1.1.2
  have hClustDiam := hcert.1.1.1.2
  have hSpansHalf := hcert.1.1.2
  have hRGap_all := hcert.1.2
  have hSeps_ok := (all_range_iff cert.base.sites.size _).mp hcert.2
  simp only [cellEdgeHPsF_eq] at hSeps_ok

  unfold checkIntervalBounds at hbounds
  unfold checkClusterDims checkDims at hdims
  unfold checkAdet at hAdet
  unfold checkDens at hdens
  unfold checkColorsSites at hcol_sites
  unfold checkGram at hGram
  unfold checkC0 at hC0
  unfold checkCorner at hCorner
  unfold checkDInner at hDInner
  unfold checkRInner at hRInner
  unfold checkIntervalClusterDiam at hClustDiam
  unfold checkSpansHalfFast at hSpansHalf
  unfold checkRGap at hRGap_all
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
    at hbounds hdims hAdet hdens hcol_sites

  have hdLo_den : Q.posDen icert.dLo = true := hbounds.1.1.1.1.1.1
  have hdHi_den : Q.posDen icert.dHi = true := hbounds.1.1.1.1.1.2
  have hdLo_pos_q : Q.lt Q.zero icert.dLo = true := hbounds.1.1.1.1.2
  have hdLo_lt_dHi_q : Q.lt icert.dLo icert.dHi = true := hbounds.1.1.1.2
  have hk_eq6 : cert.base.k = 6 := hbounds.1.1.2
  have hdSq_unit_eq : ∀ c < 5, Q.eq (cert.base.dSqByColor.getD c Q.zero) Q.one = true :=
    (all_range_iff 5 _).mp hbounds.1.2
  have hdSq_5_eq : Q.eq (cert.base.dSqByColor.getD 5 Q.zero) (Q.sq icert.dHi) = true := hbounds.2

  have hdLo_pos_R : (0 : R) < evalQ icert.dLo := by
    have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hdLo_den) hdLo_pos_q
    rwa [evalQ_zero] at this
  have hd_pos_R : (0 : R) < d := lt_trans_r hdLo_pos_R hdLo
  have hdLo_sq_lt_d : evalQ (R := R) (Q.sq icert.dLo) < d * d := by
    rw [evalQ_sq (posDen_iff.mp hdLo_den)]
    exact sq_lt_sq_of_pos_r hdLo_pos_R hdLo
  have hd_sq_lt_dHi : d * d < evalQ (R := R) (Q.sq icert.dHi) := by
    rw [evalQ_sq (posDen_iff.mp hdHi_den)]
    exact sq_lt_sq_of_pos_r hd_pos_R hdHi

  have hM_pos : 0 < cert.base.sites.size := hdims.1.1.1.1.2
  have hA_pos : cert.base.matA.posDen = true := hAdet.1
  have hA_det_nz : cert.base.matA.det.num ≠ 0 := hAdet.2
  have hlam_pos : Q.posDen cert.base.lambdaMin = true := hdens.1.1.1
  have hbc_pos : Q.posDen cert.base.bCornerSq = true := hdens.1.1.2
  have hc0_pos : Q.posDen cert.base.c0Bound = true := hdens.1.2
  have hdi_pos : Q.posDen cert.base.dInnerSq = true := hdens.2
  have hcolors_ok : ∀ c < cert.base.k,
      Q.posDen (cert.base.dSqByColor.getD c Q.zero) = true ∧
      Q.posDen (cert.base.bSpanSqByColor.getD c Q.zero) = true ∧
      Q.le Q.zero (cert.base.dSqByColor.getD c Q.zero) = true ∧
      Q.le Q.zero (cert.base.bSpanSqByColor.getD c Q.zero) = true := by
    intro c hc
    have h1 := (all_range_iff cert.base.k _).mp hcol_sites.1 c hc
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have hsites_ok : ∀ i < cert.base.sites.size,
      Q2.posDen (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
      Q.posDen (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true ∧
      (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).color < cert.base.k := by
    intro i hi
    have h1 := (all_range_iff cert.base.sites.size _).mp hcol_sites.2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hsites_den : ∀ i < cert.base.sites.size,
      Q2.posDen (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).p = true ∧
      Q.posDen (cert.base.sites.getD i ⟨Q2.zero, Q.zero, 0⟩).w = true :=
    fun i hi => ⟨(hsites_ok i hi).1, (hsites_ok i hi).2.1⟩
  have hRGap_all := (all_range_iff cert.base.k _).mp hRGap_all

  -- Gram bound in R
  have hv1_den : Q2.posDen cert.base.matA.c1 = true := (Bool.and_eq_true _ _).mp hA_pos |>.1
  have hv2_den : Q2.posDen cert.base.matA.c2 = true := (Bool.and_eq_true _ _).mp hA_pos |>.2
  have hgram_R : ∀ t1 t2 : R,
      evalQ (R := R) cert.base.lambdaMin * (t1 * t1 + t2 * t2) ≤
      normSqR (cert.base.matA.mulR (t1, t2)) := by
    intro t1 t2
    simp only [Bool.and_eq_true] at hGram
    have hg00_den := posDen_Q2_normSq hv1_den
    have hg11_den := posDen_Q2_normSq hv2_den
    have hg01_den := posDen_Q2_dot hv1_den hv2_den
    have hlt00 : evalQ (R := R) cert.base.lambdaMin < normSqR (evalQ2 cert.base.matA.c1) := by
      have := evalQ_lt_of_lt (R := R) (posDen_iff.mp hlam_pos) (posDen_iff.mp hg00_den) hGram.1.2
      rwa [evalQ_normSq hv1_den] at this
    have hdet_le : dotR (evalQ2 (R := R) cert.base.matA.c1) (evalQ2 (R := R) cert.base.matA.c2) *
        dotR (evalQ2 (R := R) cert.base.matA.c1) (evalQ2 (R := R) cert.base.matA.c2) ≤
        (normSqR (evalQ2 (R := R) cert.base.matA.c1) - evalQ cert.base.lambdaMin) *
        (normSqR (evalQ2 (R := R) cert.base.matA.c2) - evalQ cert.base.lambdaMin) := by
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
    exact gram_quad_ge (evalQ2 cert.base.matA.c1) (evalQ2 cert.base.matA.c2)
      (evalQ cert.base.lambdaMin) t1 t2 hlt00 hdet_le

  -- Fundamental domain reduction + polygon containment for any point `p : R × R`
  have reduce_and_contain : ∀ p : R × R,
      ∃ (n1 n2 : Int) (idx : Nat) (s1 s2 : Int) (z : R × R)
        (t : Nat) (ht : t < (cert.base.cells.getD idx ⟨Q2.zero, #[]⟩).edges.size) (α β γ : R),
        idx < cert.base.sites.size ∧
        p = addR2 z (cert.base.matA.mulR (ofIntR (n1 + s1), ofIntR (n2 + s2))) ∧
        (powerColoring cert.base p).1 = (cert.base.sites.getD idx ⟨Q2.zero, Q.zero, 0⟩).color ∧
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        let cell := cert.base.cells.getD idx ⟨Q2.zero, #[]⟩
        let m := cell.edges.size
        0 < m ∧
        z = addR2 (smulR2 α (evalQ2 cell.origin))
              (addR2 (smulR2 β (evalQ2 (cell.edges.getD t ⟨Q2.zero, []⟩).v))
                     (smulR2 γ (evalQ2 (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v))) ∧
        (∀ eIdx < m, dotR (evalQ2 (edgeHP cell eIdx).1) z ≤ evalQ (edgeHP cell eIdx).2) := by
    intro p
    let u := cert.base.matA.inv.mulR p
    let n1 := floorR u.1; let n2 := floorR u.2
    let p0 := reduceToFund cert.base p
    let w := winnerCand cert.base p0
    have hwin := winnerCand_mem_and_le cert.base p0 hM_pos
    have hw_mem := mem_candList hwin.1
    have hidx_lt : w.1 < cert.base.sites.size := hw_mem.1
    let u01 : R := u.1 - ofIntR n1; let u02 : R := u.2 - ofIntR n2
    have hu01_nonneg : 0 ≤ u01 := sub_nonneg_of_le_r (ArchOrderedField.floor_le u.1)
    have hu01_le1 : u01 ≤ 1 := by
      have hlt : u.1 < ofIntR n1 + 1 := ArchOrderedField.lt_floor_add_one u.1
      have hsub := sub_pos_of_lt_r hlt
      have heq : ofIntR n1 + 1 - u.1 = 1 - (u.1 - ofIntR n1) := by
        simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
      rw [heq] at hsub; exact le_of_lt_r (lt_of_sub_pos_r hsub)
    have hu02_nonneg : 0 ≤ u02 := sub_nonneg_of_le_r (ArchOrderedField.floor_le u.2)
    have hu02_le1 : u02 ≤ 1 := by
      have hlt : u.2 < ofIntR n2 + 1 := ArchOrderedField.lt_floor_add_one u.2
      have hsub := sub_pos_of_lt_r hlt
      have heq : ofIntR n2 + 1 - u.2 = 1 - (u.2 - ofIntR n2) := by
        simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
      rw [heq] at hsub; exact le_of_lt_r (lt_of_sub_pos_r hsub)
    have hp0_eq : p0 = cert.base.matA.mulR (u01, u02) := by
      have hp_inv := mat2Q_mulR_mulInv cert.base.matA hA_pos hA_det_nz p
      change subR2 p (cert.base.matA.mulR (ofIntR n1, ofIntR n2)) =
          cert.base.matA.mulR (u.1 - ofIntR n1, u.2 - ofIntR n2)
      calc subR2 p (cert.base.matA.mulR (ofIntR n1, ofIntR n2))
          = subR2 (cert.base.matA.mulR (cert.base.matA.inv.mulR p))
                  (cert.base.matA.mulR (ofIntR n1, ofIntR n2)) := by rw [hp_inv]
        _ = cert.base.matA.mulR (u.1 - ofIntR n1, u.2 - ofIntR n2) := by rw [← mat2Q_mulR_sub]; rfl
    have hcorner_dist : ∀ (qQ : Q2) (B : R),
        (∀ c ∈ [Q2.zero, cert.base.matA.c1, cert.base.matA.c2, Q2.add cert.base.matA.c1 cert.base.matA.c2],
          distSqR (evalQ2 c) (evalQ2 qQ) ≤ B) →
        distSqR p0 (evalQ2 qQ) ≤ B := by
      intro qQ B hcs
      have hd00 : distSqR (0, 0) (evalQ2 qQ) ≤ B := by
        simpa [evalQ2, Q2.zero, evalQ_zero] using hcs Q2.zero (by simp)
      have hd10 := hcs cert.base.matA.c1 (by simp)
      have hd01 := hcs cert.base.matA.c2 (by simp)
      have hd11 : distSqR (addR2 (evalQ2 cert.base.matA.c1) (evalQ2 cert.base.matA.c2)) (evalQ2 qQ) ≤ B := by
        have h := hcs (Q2.add cert.base.matA.c1 cert.base.matA.c2) (by simp)
        rwa [evalQ2_add hv1_den hv2_den] at h
      rw [hp0_eq]
      exact distSqR_unitSquare_le (evalQ2 cert.base.matA.c1) (evalQ2 cert.base.matA.c2) (evalQ2 qQ)
        u01 u02 B hu01_nonneg hu01_le1 hu02_nonneg hu02_le1 hd00 hd10 hd01 hd11
    have hcorner_mem_den : ∀ c ∈ [Q2.zero, cert.base.matA.c1, cert.base.matA.c2,
        Q2.add cert.base.matA.c1 cert.base.matA.c2], Q2.posDen c = true := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · decide
      · exact hv1_den
      · exact hv2_den
      · exact posDen_Q2_add hv1_den hv2_den
    have hpow0_le' : candPowDist cert.base p0 (0, 0, 0) ≤ evalQ cert.base.c0Bound := by
      let s0 := cert.base.sites.getD 0 ⟨Q2.zero, Q.zero, 0⟩
      have hs0 := hsites_den 0 hM_pos
      have hc0_all := (all_list_iff _ _).mp hC0
      have hdist : distSqR p0 (evalQ2 s0.p) ≤ evalQ cert.base.c0Bound + evalQ s0.w := by
        apply hcorner_dist s0.p (evalQ cert.base.c0Bound + evalQ s0.w)
        intro c hc
        have hc_den := hcorner_mem_den c hc
        have hd_den := posDen_Q2_distSq hc_den hs0.1
        have hle := evalQ_le_of_le (R := R) (posDen_iff.mp (posDen_sub hd_den hs0.2))
          (posDen_iff.mp hc0_pos) (hc0_all c hc)
        rw [evalQ_sub (posDen_iff.mp hd_den) (posDen_iff.mp hs0.2), evalQ_distSq hc_den hs0.1] at hle
        have h1 := add_le_add_right_r hle (evalQ s0.w); rwa [sub_add_cancel_r] at h1
      have hsub := add_le_add_right_r hdist (-evalQ s0.w)
      rw [add_assoc_r, add_neg_r, add_zero_r] at hsub
      have hc0_eq : candCenter (R := R) cert.base (0, 0, 0) = evalQ2 s0.p := by
        simp [candCenter, s0, Mat2Q.mulR, ofInt_zero_r, smulR2, zero_mul_r, addR2, add_zero_r]
      change distSqR p0 (candCenter cert.base (0, 0, 0)) - evalQ s0.w ≤ evalQ cert.base.c0Bound
      rwa [hc0_eq]
    have hs_in_box : -(cert.base.rInner : Int) ≤ w.2.1 ∧ w.2.1 ≤ (cert.base.rInner : Int) ∧
        -(cert.base.rInner : Int) ≤ w.2.2 ∧ w.2.2 ≤ (cert.base.rInner : Int) := by
      apply Classical.byContradiction; intro hnot
      have hsq_ge : (((cert.base.rInner + 1 : Nat) : Int)) * (((cert.base.rInner + 1 : Nat) : Int)) ≤
          w.2.1 * w.2.1 + w.2.2 * w.2.2 := by
        have h1 : (cert.base.rInner : Int) + 1 ≤ w.2.1 ∨ w.2.1 ≤ -((cert.base.rInner : Int) + 1) ∨
            (cert.base.rInner : Int) + 1 ≤ w.2.2 ∨ w.2.2 ≤ -((cert.base.rInner : Int) + 1) := by omega
        have sq_mono : ∀ a b : Int, 0 ≤ a → a ≤ b → a * a ≤ b * b := fun a b ha hab =>
          Int.mul_le_mul hab hab ha (Int.le_trans ha hab)
        have hpos_r : (0 : Int) ≤ ((cert.base.rInner + 1 : Nat) : Int) := by omega
        rcases h1 with h | h | h | h
        · have hs := sq_mono _ _ hpos_r h; have := int_sq_nonneg w.2.2; omega
        · have hs := sq_mono _ (-w.2.1) hpos_r (by omega)
          have heq : (-w.2.1) * (-w.2.1) = w.2.1 * w.2.1 := Int.neg_mul_neg _ _
          have := int_sq_nonneg w.2.2; omega
        · have hs := sq_mono _ _ hpos_r h; have := int_sq_nonneg w.2.1; omega
        · have hs := sq_mono _ (-w.2.2) hpos_r (by omega)
          have heq : (-w.2.2) * (-w.2.2) = w.2.2 * w.2.2 := Int.neg_mul_neg _ _
          have := int_sq_nonneg w.2.1; omega
      have hsq_R : ofIntR (R := R) (((cert.base.rInner + 1 : Nat) : Int) * ((cert.base.rInner + 1 : Nat) : Int)) ≤
          ofIntR w.2.1 * ofIntR w.2.1 + ofIntR w.2.2 * ofIntR w.2.2 := by
        simpa [ofInt_add_r, ofInt_mul_r] using ofInt_le_r (R := R) hsq_ge
      have hlam_nonneg : (0 : R) ≤ evalQ cert.base.lambdaMin := by
        have hg := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hGram).1 |>.1
        exact le_of_lt_r (by
          have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hlam_pos) hg
          rwa [evalQ_zero] at this)
      let uShift := cert.base.matA.mulR (ofIntR (R := R) w.2.1, ofIntR w.2.2)
      have hu_lb : evalQ (R := R) cert.base.lambdaMin *
          ofIntR (((cert.base.rInner + 1 : Nat) : Int) * ((cert.base.rInner + 1 : Nat) : Int)) ≤ normSqR uShift :=
        le_trans_r (mul_le_mul_of_nonneg_left_r hlam_nonneg hsq_R) (hgram_R (ofIntR w.2.1) (ofIntR w.2.2))
      let sw := cert.base.sites.getD w.1 ⟨Q2.zero, Q.zero, 0⟩
      have hsw := hsites_den w.1 hidx_lt
      let vOff := subR2 p0 (evalQ2 sw.p)
      have hv_ub : normSqR vOff ≤ evalQ cert.base.bCornerSq := by
        change distSqR p0 (evalQ2 sw.p) ≤ evalQ cert.base.bCornerSq
        apply hcorner_dist sw.p (evalQ cert.base.bCornerSq)
        intro c hc
        have hc_den := hcorner_mem_den c hc
        have hcall := (all_list_iff _ _).mp hCorner c hc
        have hi_le := (all_range_iff cert.base.sites.size _).mp hcall w.1 hidx_lt
        have hd_den := posDen_Q2_distSq hc_den hsw.1
        have hle := evalQ_le_of_le (R := R) (posDen_iff.mp hd_den) (posDen_iff.mp hbc_pos) hi_le
        rwa [evalQ_distSq hc_den hsw.1] at hle
      simp only [Bool.and_eq_true] at hDInner hRInner
      have hd_nonneg : (0 : R) ≤ evalQ cert.base.dInnerSq := by
        have := evalQ_le_of_le (R := R) (by decide) (posDen_iff.mp hdi_pos) hDInner.1.2
        rwa [evalQ_zero] at this
      let rIn1 : Int := ((cert.base.rInner + 1 : Nat) : Int)
      let uInSq := Q.mul cert.base.lambdaMin (Q.ofInt (rIn1 * rIn1))
      have huIn_den : Q.posDen uInSq = true := posDen_mul hlam_pos (posDen_Q_ofInt _)
      have hpos_in : evalQ (R := R) cert.base.bCornerSq + evalQ cert.base.dInnerSq <
          evalQ cert.base.lambdaMin * ofIntR (rIn1 * rIn1) := by
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_add hbc_pos hdi_pos))
          (posDen_iff.mp huIn_den) hRInner.1
        rw [evalQ_add (posDen_iff.mp hbc_pos) (posDen_iff.mp hdi_pos),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt _)), evalQ_ofInt] at hlt
        exact hlt
      have hdisc_in : ofIntR (R := R) 4 * evalQ cert.base.bCornerSq * evalQ cert.base.dInnerSq <
          (evalQ cert.base.lambdaMin * ofIntR (rIn1 * rIn1) - evalQ cert.base.bCornerSq - evalQ cert.base.dInnerSq) *
          (evalQ cert.base.lambdaMin * ofIntR (rIn1 * rIn1) - evalQ cert.base.bCornerSq - evalQ cert.base.dInnerSq) := by
        have h4d := posDen_mul (by decide : Q.posDen (Q.ofInt 4) = true) (posDen_mul hbc_pos hdi_pos)
        have hsd := posDen_sub (posDen_sub huIn_den hbc_pos) hdi_pos
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp h4d) (posDen_iff.mp (posDen_mul hsd hsd)) hRInner.2
        rw [evalQ_mul (by decide) (posDen_iff.mp (posDen_mul hbc_pos hdi_pos)),
            evalQ_mul (posDen_iff.mp hbc_pos) (posDen_iff.mp hdi_pos), evalQ_ofInt,
            evalQ_mul (posDen_iff.mp hsd) (posDen_iff.mp hsd),
            evalQ_sub (posDen_iff.mp (posDen_sub huIn_den hbc_pos)) (posDen_iff.mp hdi_pos),
            evalQ_sub (posDen_iff.mp huIn_den) (posDen_iff.mp hbc_pos),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt _)), evalQ_ofInt] at hlt
        rwa [mul_assoc_r (ofIntR 4)]
      have hgt_di := normSq_sub_gt_of_bounds uShift vOff
        (evalQ cert.base.lambdaMin * ofIntR (rIn1 * rIn1)) (evalQ cert.base.bCornerSq) (evalQ cert.base.dInnerSq)
        hu_lb hv_ub hd_nonneg hpos_in hdisc_in
      have hd_eq : distSqR uShift vOff = distSqR p0 (candCenter cert.base w) := by
        rw [distSqR_comm]; simp only [distSqR, vOff, uShift, subR2, candCenter, addR2]
        rw [sub_add_eq_sub_sub_r p0.1, sub_add_eq_sub_sub_r p0.2]
      rw [hd_eq] at hgt_di
      have hc0w : evalQ (R := R) cert.base.c0Bound + evalQ sw.w ≤ evalQ cert.base.dInnerSq := by
        have hi := (all_range_iff cert.base.sites.size _).mp hDInner.2 w.1 hidx_lt
        have hle := evalQ_le_of_le (R := R) (posDen_iff.mp (posDen_add hc0_pos hsw.2)) (posDen_iff.mp hdi_pos) hi
        rwa [evalQ_add (posDen_iff.mp hc0_pos) (posDen_iff.mp hsw.2)] at hle
      have hc0_lt : evalQ (R := R) cert.base.c0Bound < candPowDist cert.base p0 w := by
        have hlt := lt_of_le_of_lt_r hc0w hgt_di
        have h1 := sub_pos_of_lt_r hlt
        have heq : distSqR p0 (candCenter cert.base w) - (evalQ cert.base.c0Bound + evalQ sw.w) =
            (distSqR p0 (candCenter cert.base w) - evalQ sw.w) - evalQ cert.base.c0Bound := by
          simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
        rw [heq] at h1; exact lt_of_sub_pos_r h1
      have h0mem := candList_mem cert.base.sites.size cert.base.rBox 0 0 0 hM_pos (by omega) (by omega)
      exact lt_irrefl_r (evalQ (R := R) cert.base.c0Bound) (lt_of_lt_of_le_r hc0_lt (le_trans_r (hwin.2 (0, 0, 0) h0mem) hpow0_le'))
    let aVec : R × R := cert.base.matA.mulR (ofIntR (R := R) n1, ofIntR (R := R) n2)
    let bVec : R × R := cert.base.matA.mulR (ofIntR (R := R) w.2.1, ofIntR (R := R) w.2.2)
    let z : R × R := subR2 p0 bVec
    have hp_eq : p = addR2 z (cert.base.matA.mulR (ofIntR (R := R) (n1 + w.2.1), ofIntR (R := R) (n2 + w.2.2))) := by
      have hsum_A : cert.base.matA.mulR (ofIntR (R := R) (n1 + w.2.1), ofIntR (R := R) (n2 + w.2.2)) = addR2 aVec bVec := by
        dsimp only [aVec, bVec]; rw [ofInt_add_r (R := R), ofInt_add_r (R := R)]
        exact mat2Q_mulR_add (R := R) cert.base.matA (ofIntR n1, ofIntR n2) (ofIntR w.2.1, ofIntR w.2.2)
      rw [hsum_A]; simp only [z, p0, reduceToFund, addR2, subR2]
      change p = ((p.1 - aVec.1 - bVec.1) + (aVec.1 + bVec.1), (p.2 - aVec.2 - bVec.2) + (aVec.2 + bVec.2))
      apply Prod.ext
      · symm; apply eq_of_add_neg_pair (t := aVec.1 + bVec.1); simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
      · symm; apply eq_of_add_neg_pair (t := aVec.2 + bVec.2); simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
    have hbis_z : ∀ cand : Nat × Int × Int,
        (cand.1 < cert.base.sites.size ∧ -(cert.base.rNbr : Int) ≤ cand.2.1 ∧ cand.2.1 ≤ (cert.base.rNbr : Int) ∧
          -(cert.base.rNbr : Int) ≤ cand.2.2 ∧ cand.2.2 ≤ (cert.base.rNbr : Int)) →
        dotR (evalQ2 (bisectorHP cert.base w.1 cand).1) z ≤ evalQ (bisectorHP cert.base w.1 cand).2 := by
      intro cand ⟨hc_lt, hc1, hc1', hc2, hc2'⟩
      have hmem_shift := candList_mem cert.base.sites.size cert.base.rBox cand.1 (w.2.1 + cand.2.1) (w.2.2 + cand.2.2)
        hc_lt (by omega) (by omega)
      have hle_p0 := hwin.2 _ hmem_shift
      have hshift_pow : ∀ (idx0 : Nat) (d1 d2 : Int),
          candPowDist cert.base p0 (idx0, w.2.1 + d1, w.2.2 + d2) = candPowDist cert.base z (idx0, d1, d2) := by
        intro idx0 d1 d2; simp only [candPowDist, candCenter]; congr 1
        have hA_sum : cert.base.matA.mulR (ofIntR (R := R) (w.2.1 + d1), ofIntR (R := R) (w.2.2 + d2)) =
            addR2 bVec (cert.base.matA.mulR (ofIntR (R := R) d1, ofIntR (R := R) d2)) := by
          rw [ofInt_add_r (R := R), ofInt_add_r (R := R)]
          exact mat2Q_mulR_add (R := R) cert.base.matA (ofIntR w.2.1, ofIntR w.2.2) (ofIntR d1, ofIntR d2)
        rw [hA_sum]; simp only [distSqR, z, bVec, subR2, addR2]
        have hc : ∀ a b s t : R, a - (t + (b + s)) = (a - b) - (t + s) := by
          intro a b s t; simp only [sub_eq_add_neg_r, neg_add_r]; ac_rfl
        rw [hc p0.1 _ _ _, hc p0.2 _ _ _]
      have hw0 : candPowDist cert.base z (w.1, 0, 0) = candPowDist cert.base p0 (w.1, w.2.1, w.2.2) := by
        have := hshift_pow w.1 0 0; rw [Int.add_zero, Int.add_zero] at this; exact this.symm
      rw [← hw0, hshift_pow cand.1 cand.2.1 cand.2.2] at hle_p0
      exact bisector_ineq_of_powDist_le cert.base hA_pos hsites_den hidx_lt hc_lt cand.2.1 cand.2.2 z hle_p0
    have hcell := hCells_all w.1 hidx_lt
    unfold checkClusterCell at hcell
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
    let cell := cert.base.cells.getD w.1 ⟨Q2.zero, #[]⟩
    let m := cell.edges.size
    have hm_ge3 : 3 ≤ m := hcell.1.1.1.1.2
    have hm_pos : 0 < m := by omega
    have horig_den : Q2.posDen cell.origin = true := hcell.1.1.1.1.1
    have hokVerts : checkCellVerts cell = true := hcell.1.1.1.2
    unfold checkCellVerts at hokVerts
    have hverts_den : ∀ t < m, Q2.posDen (cell.edges.getD t ⟨Q2.zero, []⟩).v = true := (all_range_iff m _).mp hokVerts
    have hokCentroid : checkCellCentroid cell = true := hcell.1.1.2
    unfold checkCellCentroid at hokCentroid
    have hokCCW_b : checkCellCCW cell = true := hcell.1.2
    unfold checkCellCCW at hokCCW_b
    have hokCCW := (all_range_iff m _).mp hokCCW_b
    have hokEdges_b : checkClusterCellEdges cert.base w.1 cell = true := hcell.2
    unfold checkClusterCellEdges at hokEdges_b
    have hokEdges := (all_range_iff m _).mp hokEdges_b
    let vsQ : List Q2 := (List.range m).map fun t => (cell.edges.getD t ⟨Q2.zero, []⟩).v
    let vsR : List (R × R) := vsQ.map evalQ2
    have hvsR_len : vsR.length = m := by simp [vsR, vsQ]
    have hvsR_get : ∀ (t : Nat) (ht : t < vsR.length), vsR[t]'ht = evalQ2 (cell.edges.getD t ⟨Q2.zero, []⟩).v := by
      intro t ht
      have htm : t < m := by omega
      simp [vsR, vsQ, htm]
    have hcentR : (vsR.map (fun v => subR2 v (evalQ2 cell.origin))).foldl addR2 (0, 0) = (0, 0) := by
      have hvsQ_den : ∀ x ∈ vsQ, Q2.posDen x = true := by
        intro x hx; simp only [vsQ, List.mem_map, List.mem_range] at hx; obtain ⟨t, ht, rfl⟩ := hx; exact hverts_den t ht
      have hsumV_den := list_foldl_Q2_add_posDen vsQ Q2.zero (by decide) hvsQ_den
      have hcent_eq : evalQ2 (R := R) (Q2.smul (Q.ofInt (m : Int)) cell.origin) =
          evalQ2 (R := R) (vsQ.foldl Q2.add Q2.zero) := by
        have hm_den := posDen_Q2_smul (posDen_Q_ofInt (m : Int)) horig_den
        have hfold_eq : (List.range m).foldl (fun acc t => Q2.add acc (cell.edges.getD t ⟨Q2.zero, []⟩).v) Q2.zero =
            vsQ.foldl Q2.add Q2.zero :=
          foldl_map_eq (List.range m) (fun t => (cell.edges.getD t ⟨Q2.zero, []⟩).v) Q2.add Q2.zero
        have hokCentroid' : Q2.eq (Q2.smul (Q.ofInt (m : Int)) cell.origin) (vsQ.foldl Q2.add Q2.zero) = true := by
          rwa [← hfold_eq]
        simp only [Q2.eq, Bool.and_eq_true, Q2.posDen, posDen_iff] at hokCentroid' hm_den hsumV_den
        exact Prod.ext (evalQ_eq_of_eq hm_den.1 hsumV_den.1 hokCentroid'.1)
                       (evalQ_eq_of_eq hm_den.2 hsumV_den.2 hokCentroid'.2)
      have hsum_eval : evalQ2 (R := R) (vsQ.foldl Q2.add Q2.zero) = vsR.foldl addR2 (0, 0) := by
        rw [list_foldl_Q2_add_eval vsQ Q2.zero (by decide) hvsQ_den]
        simp only [vsR, evalQ2, Q2.zero, evalQ_zero]
      rw [evalQ2_smul (posDen_Q_ofInt (m : Int)) horig_den, evalQ_ofInt, hsum_eval] at hcent_eq
      rw [list_foldl_subR2 vsR (evalQ2 cell.origin) (0, 0), hvsR_len, ← hcent_eq]
      simp only [subR2, sub_self_r]
    have hccwR : ∀ t (ht : t < vsR.length),
        0 < det2R (subR2 (vsR[t]'ht) (evalQ2 cell.origin))
                  (subR2 (vsR[(t + 1) % vsR.length]'(Nat.mod_lt _ (by omega))) (evalQ2 cell.origin)) := by
      intro t ht
      have htm : t < m := by omega
      have hnxt : (t + 1) % m < m := Nat.mod_lt _ hm_pos
      have hmod_eq : (t + 1) % vsR.length = (t + 1) % m := by rw [hvsR_len]
      simp only [hmod_eq]; rw [hvsR_get t ht, hvsR_get ((t + 1) % m) (by omega)]
      have hccw_t := hokCCW t htm
      have hd0 := posDen_Q2_sub (hverts_den t htm) horig_den
      have hd1 := posDen_Q2_sub (hverts_den ((t + 1) % m) hnxt) horig_den
      have hdet_den : Q.posDen (Q2.det2 (Q2.sub (cell.edges.getD t ⟨Q2.zero, []⟩).v cell.origin)
          (Q2.sub (cell.edges.getD ((t + 1) % m) ⟨Q2.zero, []⟩).v cell.origin)) = true := by
        simp only [Q2.posDen, Bool.and_eq_true] at hd0 hd1
        exact posDen_sub (posDen_mul hd0.1 hd1.2) (posDen_mul hd0.2 hd1.1)
      have hlt := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hdet_den) hccw_t
      rw [evalQ_zero, evalQ_det2 hd0 hd1, evalQ2_sub (hverts_den t htm) horig_den,
          evalQ2_sub (hverts_den ((t + 1) % m) hnxt) horig_den] at hlt
      exact hlt
    have hedges_dot_z : ∀ t (ht : t < m), dotR (evalQ2 (edgeHP cell t).1) z ≤ evalQ (edgeHP cell t).2 := by
      intro t ht; have hfk_t := hokEdges t ht; have hhp_den := edgeHP_posDen cell hverts_den t
      exact farkasGenFast_sound
        (fun (j, s1, s2) => decide (j < cert.base.sites.size ∧
            -(cert.base.rNbr : Int) ≤ s1 ∧ s1 ≤ (cert.base.rNbr : Int) ∧
            -(cert.base.rNbr : Int) ≤ s2 ∧ s2 ≤ (cert.base.rNbr : Int)))
        (bisectorHP cert.base w.1) (cell.edges.getD t ⟨Q2.zero, []⟩).farkas
        (edgeHP cell t).1 (edgeHP cell t).2
        (fun (j, s1, s2) hval => by simp only [decide_eq_true_eq] at hval; exact bisectorHP_posDen cert.base hA_pos hsites_den hidx_lt hval.1 s1 s2)
        hfk_t hhp_den.1 hhp_den.2 z
        (fun (j, s1, s2) hval => by simp only [decide_eq_true_eq] at hval; exact hbis_z (j, s1, s2) hval)
    have hedgesR : ∀ t (ht : t < vsR.length),
        0 ≤ orientR (vsR[t]'ht) (vsR[(t + 1) % vsR.length]'(Nat.mod_lt _ (by omega))) z := by
      intro t ht
      have htm : t < m := by omega
      have hnxt : (t + 1) % m < m := Nat.mod_lt _ hm_pos
      have hmod_eq : (t + 1) % vsR.length = (t + 1) % m := by rw [hvsR_len]
      simp only [hmod_eq]; rw [hvsR_get t ht, hvsR_get ((t + 1) % m) (by omega)]
      have hdot_le := hedges_dot_z t htm
      have hv0_m : Q2.posDen (cell.edges.getD (t % m) ⟨Q2.zero, []⟩).v = true := by
        rw [Nat.mod_eq_of_lt htm]; exact hverts_den t htm
      have hpe := edgeHP_eval (R := R) cell t hm_pos hv0_m (hverts_den ((t + 1) % m) hnxt)
      rw [Nat.mod_eq_of_lt htm] at hpe
      rw [hpe.2, hpe.1] at hdot_le
      exact (orientR_eq_edgeHP _ _ z).mp hdot_le
    obtain ⟨t, ht_len, α, β, γ, hα, hβ, hγ, hsum1, hz_tri⟩ :=
      polygon_containment_barycentric (evalQ2 cell.origin) vsR z (by omega) hcentR hccwR hedgesR
    have ht_m : t < m := by omega
    have hnxt_eq : (t + 1) % vsR.length = (t + 1) % m := by rw [hvsR_len]
    have hnxt_len : (t + 1) % m < vsR.length := by rw [hvsR_len]; exact Nat.mod_lt _ hm_pos
    simp only [hnxt_eq] at hz_tri
    rw [hvsR_get t ht_len, hvsR_get ((t + 1) % m) hnxt_len] at hz_tri
    have hcol_eq : (powerColoring cert.base p).1 = (cert.base.sites.getD w.1 ⟨Q2.zero, Q.zero, 0⟩).color := by
      have hc_lt := (hsites_ok w.1 hidx_lt).2.2
      unfold powerColoring; dsimp only; exact Nat.mod_eq_of_lt hc_lt
    exact ⟨n1, n2, w.1, w.2.1, w.2.2, z, t, ht_m, α, β, γ, hidx_lt, hp_eq, hcol_eq,
      hα, hβ, hγ, hsum1, hm_pos, hz_tri, hedges_dot_z⟩

  -- Apply reduce_and_contain to x and y
  obtain ⟨nx1, nx2, ix, sx1, sx2, zx, tx, htx, αx, βx, γx, hix_lt, hx_eq, hcolx,
    hαx, hβx, hγx, hsumx, hmx_pos, hzx_tri, hzx_edges⟩ := reduce_and_contain x
  obtain ⟨ny1, ny2, jy, sy1, sy2, zy, ty, hty, αy, βy, γy, hjy_lt, hy_eq, hcoly,
    hαy, hβy, hγy, hsumy, hmy_pos, hzy_tri, hzy_edges⟩ := reduce_and_contain y
  have hcol_same : (cert.base.sites.getD ix ⟨Q2.zero, Q.zero, 0⟩).color =
      (cert.base.sites.getD jy ⟨Q2.zero, Q.zero, 0⟩).color := by rw [← hcolx, ← hcoly, hsame]
  let cColor := (cert.base.sites.getD ix ⟨Q2.zero, Q.zero, 0⟩).color
  have hcColor_lt : cColor < cert.base.k := (hsites_ok ix hix_lt).2.2
  have hcol_x_eq : (powerColoring cert.base x).1 = cColor := hcolx
  rw [hcol_x_eq]

  have hd_ok := hcolors_ok cColor hcColor_lt
  let dSqSepQ := cert.base.dSqByColor.getD cColor Q.zero
  let dSqDiamQ := diamDSqOf icert cColor
  let bSqQ := cert.base.bSpanSqByColor.getD cColor Q.zero
  let dSqSepR : R := evalQ dSqSepQ
  let dSqDiamR : R := evalQ dSqDiamQ
  let bSqR : R := evalQ bSqQ

  have hdSqDiam_den : Q.posDen dSqDiamQ = true := by
    dsimp only [dSqDiamQ, diamDSqOf]
    split
    · exact posDen_mul hdLo_den hdLo_den
    · decide
  have hdSqDiam_pos : (0 : R) < dSqDiamR := by
    dsimp only [dSqDiamR, dSqDiamQ, diamDSqOf]
    split
    · rw [evalQ_sq (posDen_iff.mp hdLo_den)]; exact mul_pos_r hdLo_pos_R hdLo_pos_R
    · rw [evalQ_one]; exact zero_lt_one_r

  have hdiam_le_target : dSqDiamR ≤ (if cColor = 5 then d * d else 1) := by
    dsimp only [dSqDiamR, dSqDiamQ, diamDSqOf]
    by_cases hc5 : cColor = 5
    · simp [hc5]; exact le_of_lt_r hdLo_sq_lt_d
    · have hc5b : (cColor == 5) = false := beq_false_of_ne hc5
      simp [hc5, hc5b, evalQ_one, le_refl_r]

  have htarget_le_sep : (if cColor = 5 then d * d else (1 : R)) ≤ dSqSepR := by
    dsimp only [dSqSepR, dSqSepQ]
    by_cases hc5 : cColor = 5
    · rw [if_pos hc5, hc5]
      have heq := evalQ_eq_of_eq (R := R) (posDen_iff.mp (by rw [← hc5]; exact hd_ok.1))
        (posDen_iff.mp (posDen_mul hdHi_den hdHi_den)) hdSq_5_eq
      rw [heq]; exact le_of_lt_r hd_sq_lt_dHi
    · rw [if_neg hc5]
      have hc_lt5 : cColor < 5 := by omega
      have heq := evalQ_eq_of_eq (R := R) (posDen_iff.mp hd_ok.1) (by decide) (hdSq_unit_eq cColor hc_lt5)
      rw [heq, evalQ_one]; exact le_refl_r 1

  have cell_pts_mem : ∀ (idx : Nat) (hidx : idx < cert.base.sites.size) (t : Nat)
      (ht : t < (cert.base.cells.getD idx ⟨Q2.zero, #[]⟩).edges.size),
      let cell := cert.base.cells.getD idx ⟨Q2.zero, #[]⟩
      let pts := cellPts cell
      cell.origin ∈ pts ∧
      (cell.edges.getD t ⟨Q2.zero, []⟩).v ∈ pts ∧
      (cell.edges.getD ((t + 1) % cell.edges.size) ⟨Q2.zero, []⟩).v ∈ pts := by
    intro idx hidx t ht
    let cell := cert.base.cells.getD idx ⟨Q2.zero, #[]⟩
    have hm_pos : 0 < cell.edges.size := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
    refine ⟨by simp [cellPts], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(t + 1) % cell.edges.size, List.mem_range.mpr (Nat.mod_lt _ hm_pos), rfl⟩)⟩

  have cell_pts_den : ∀ (idx : Nat), idx < cert.base.sites.size →
      ∀ q ∈ cellPts (cert.base.cells.getD idx ⟨Q2.zero, #[]⟩), Q2.posDen q = true := by
    intro idx hidx q hq
    have hcell := hCells_all idx hidx
    unfold checkClusterCell at hcell; simp only [Bool.and_eq_true] at hcell
    have horig_den := hcell.1.1.1.1.1
    have hvis := hcell.1.1.1.2; unfold checkCellVerts at hvis
    unfold cellPts at hq
    cases List.mem_cons.mp hq with
    | inl heq => subst heq; exact horig_den
    | inr hmem =>
      rw [List.mem_map] at hmem; obtain ⟨k, hk, heq⟩ := hmem; rw [List.mem_range] at hk; subst heq
      exact (all_range_iff _ _).mp hvis k hk

  let t1 : Int := (ny1 + sy1) - (nx1 + sx1)
  let t2 : Int := (ny2 + sy2) - (nx2 + sx2)
  have hdist_xy_shift : distSqR x y =
      distSqR zx (addR2 zy (cert.base.matA.mulR (ofIntR t1, ofIntR t2))) := by
    rw [hx_eq, hy_eq]
    have hsub_int : subR2 (cert.base.matA.mulR (ofIntR (R := R) (ny1 + sy1), ofIntR (R := R) (ny2 + sy2)))
                          (cert.base.matA.mulR (ofIntR (R := R) (nx1 + sx1), ofIntR (R := R) (nx2 + sx2))) =
        cert.base.matA.mulR (ofIntR (R := R) t1, ofIntR (R := R) t2) := by
      rw [← mat2Q_mulR_sub (R := R)]; congr 1
      apply Prod.ext <;> (simp only [subR2, t1, t2, Int.sub_eq_add_neg, sub_eq_add_neg_r, ofInt_add_r (R := R), ofInt_neg_r (R := R)])
    simp only [distSqR, addR2]
    have hx_sub : (zx.1 + (cert.base.matA.mulR (ofIntR (R := R) (nx1 + sx1), ofIntR (R := R) (nx2 + sx2))).1) -
        (zy.1 + (cert.base.matA.mulR (ofIntR (R := R) (ny1 + sy1), ofIntR (R := R) (ny2 + sy2))).1) =
        zx.1 - (zy.1 + (cert.base.matA.mulR (ofIntR (R := R) t1, ofIntR (R := R) t2)).1) := by
      have h1 := congrArg Prod.fst hsub_int; simp only [subR2] at h1; rw [← h1]
      simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
    have hy_sub : (zx.2 + (cert.base.matA.mulR (ofIntR (R := R) (nx1 + sx1), ofIntR (R := R) (nx2 + sx2))).2) -
        (zy.2 + (cert.base.matA.mulR (ofIntR (R := R) (ny1 + sy1), ofIntR (R := R) (ny2 + sy2))).2) =
        zx.2 - (zy.2 + (cert.base.matA.mulR (ofIntR (R := R) t1, ofIntR (R := R) t2)).2) := by
      have h2 := congrArg Prod.snd hsub_int; simp only [subR2] at h2; rw [← h2]
      simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
    rw [hx_sub, hy_sub]

  let rawPts := (Array.range cert.base.sites.size).map fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)
  let shiftedPts := (Array.range cert.base.sites.size).map fun i =>
    let pts := rawPts.getD i []
    let cm := cert.clusterMeta.getD i ⟨0, 0, 0⟩
    if (cm.shift1 == 0) = true ∧ (cm.shift2 == 0) = true then pts
    else
      let sh := cert.base.matA.mulQ2 (Q2.ofInt cm.shift1 cm.shift2)
      pts.map (Q2.add · sh)

  have hshift_pt : ∀ (idx : Nat) (hidx : idx < cert.base.sites.size) (p : Q2)
      (hp : p ∈ cellPts (cert.base.cells.getD idx ⟨Q2.zero, #[]⟩)),
      ∃ p' ∈ shiftedPts.getD idx [], Q2.posDen p' = true ∧
        evalQ2 (R := R) p' = addR2 (evalQ2 p) (cert.base.matA.mulR
          (ofIntR (cert.clusterMeta.getD idx ⟨0, 0, 0⟩).shift1,
           ofIntR (cert.clusterMeta.getD idx ⟨0, 0, 0⟩).shift2)) := by
    intro idx hidx p hp
    have hp_den := cell_pts_den idx hidx p hp
    have hraw : rawPts.getD idx [] = cellPts (cert.base.cells.getD idx ⟨Q2.zero, #[]⟩) :=
      arr_map_range_getD cert.base.sites.size (fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) [] hidx
    rw [arr_map_range_getD cert.base.sites.size _ [] hidx, hraw]
    dsimp only
    let m := cert.clusterMeta.getD idx ⟨0, 0, 0⟩
    by_cases hzero : m.shift1 = 0 ∧ m.shift2 = 0
    · have hcond0 : (m.shift1 == 0) = true ∧ (m.shift2 == 0) = true := by
        simp only [beq_iff_eq]; exact hzero
      rw [if_pos hcond0]
      refine ⟨p, hp, hp_den, ?_⟩
      dsimp only [m] at hzero
      rw [hzero.1, hzero.2]
      apply Prod.ext <;> simp [Mat2Q.mulR, ofInt_zero_r, smulR2, zero_mul_r, addR2, add_zero_r]
    · have hcond0 : ¬ ((m.shift1 == 0) = true ∧ (m.shift2 == 0) = true) := by
        simp only [beq_iff_eq]; exact hzero
      rw [if_neg hcond0]
      let shQ := cert.base.matA.mulQ2 (Q2.ofInt m.shift1 m.shift2)
      have hsh_den : Q2.posDen shQ = true :=
        posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt _) hv1_den)
                      (posDen_Q2_smul (posDen_Q_ofInt _) hv2_den)
      refine ⟨Q2.add p shQ, List.mem_map.mpr ⟨p, hp, rfl⟩, posDen_Q2_add hp_den hsh_den, ?_⟩
      rw [evalQ2_add hp_den hsh_den, mat2Q_evalQ2_mulQ2 hA_pos (posDen_Q2_ofInt _ _)]
      simp only [evalQ2, Q2.ofInt, evalQ_ofInt]; rfl

  have hshifted_den : ∀ (idx : Nat) (hidx : idx < cert.base.sites.size),
      ∀ q ∈ shiftedPts.getD idx [], Q2.posDen q = true := by
    intro idx hidx q hq
    have hraw : rawPts.getD idx [] = cellPts (cert.base.cells.getD idx ⟨Q2.zero, #[]⟩) :=
      arr_map_range_getD cert.base.sites.size (fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) [] hidx
    rw [arr_map_range_getD cert.base.sites.size _ [] hidx, hraw] at hq
    dsimp only at hq
    let m := cert.clusterMeta.getD idx ⟨0, 0, 0⟩
    split at hq
    · exact cell_pts_den idx hidx q hq
    · rw [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
      have hsh_den : Q2.posDen (cert.base.matA.mulQ2 (Q2.ofInt m.shift1 m.shift2)) = true :=
        posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt _) hv1_den)
                      (posDen_Q2_smul (posDen_Q_ofInt _) hv2_den)
      exact posDen_Q2_add (cell_pts_den idx hidx p hp) hsh_den

  let mi := cert.clusterMeta.getD ix ⟨0, 0, 0⟩
  let mj := cert.clusterMeta.getD jy ⟨0, 0, 0⟩
  by_cases hsame_clust : mi.clusterId = mj.clusterId ∧ t1 = mj.shift1 - mi.shift1 ∧ t2 = mj.shift2 - mi.shift2
  · obtain ⟨hcid_eq, ht1_eq, ht2_eq⟩ := hsame_clust
    let sh_ix : R × R := cert.base.matA.mulR (ofIntR mi.shift1, ofIntR mi.shift2)
    let sh_jy : R × R := cert.base.matA.mulR (ofIntR mj.shift1, ofIntR mj.shift2)
    have hshift_diff : cert.base.matA.mulR (ofIntR (R := R) t1, ofIntR t2) = subR2 sh_jy sh_ix := by
      rw [ht1_eq, ht2_eq, ← mat2Q_mulR_sub (R := R)]
      congr 1; apply Prod.ext <;> (simp only [subR2, Int.sub_eq_add_neg, sub_eq_add_neg_r, ofInt_add_r (R := R), ofInt_neg_r (R := R)])
    have hdist_clust : distSqR x y = distSqR (addR2 zx sh_ix) (addR2 zy sh_jy) := by
      rw [hdist_xy_shift, hshift_diff]
      simp only [distSqR, addR2, subR2]
      have hc : ∀ a b sa sb : R, a - (b + (sb - sa)) = (a + sa) - (b + sb) := by
        intro a b sa sb; simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
      rw [hc zx.1 zy.1 sh_ix.1 sh_jy.1, hc zx.2 zy.2 sh_ix.2 sh_jy.2]
    rw [hdist_clust]
    have hsh_pair_lt : ∀ (a b : Nat) (ha : a < cert.base.sites.size) (hb : b < cert.base.sites.size)
        (hab : a ≤ b)
        (hcol_ab : (cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color = cColor)
        (hcol_eq : (cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color =
                   (cert.base.sites.getD b ⟨Q2.zero, Q.zero, 0⟩).color)
        (hcid_ab : (cert.clusterMeta.getD a ⟨0, 0, 0⟩).clusterId =
                   (cert.clusterMeta.getD b ⟨0, 0, 0⟩).clusterId)
        (pa pb : Q2)
        (hpa : pa ∈ cellPts (cert.base.cells.getD a ⟨Q2.zero, #[]⟩))
        (hpb : pb ∈ cellPts (cert.base.cells.getD b ⟨Q2.zero, #[]⟩)),
        let ma := cert.clusterMeta.getD a ⟨0, 0, 0⟩
        let mb := cert.clusterMeta.getD b ⟨0, 0, 0⟩
        distSqR (addR2 (evalQ2 (R := R) pa) (cert.base.matA.mulR (ofIntR ma.shift1, ofIntR ma.shift2)))
                (addR2 (evalQ2 (R := R) pb) (cert.base.matA.mulR (ofIntR mb.shift1, ofIntR mb.shift2))) < dSqDiamR := by
      intro a b ha hb hab hcol_ab hcol_eq hcid_ab pa pb hpa hpb ma mb
      obtain ⟨pa', hpa', hpa'_den, hpa'_eval⟩ := hshift_pt a ha pa hpa
      obtain ⟨pb', hpb', hpb'_den, hpb'_eval⟩ := hshift_pt b hb pb hpb
      have hrow := (all_range_iff cert.base.sites.size _).mp hClustDiam a ha
      simp only [Bool.and_eq_true] at hrow
      rw [← hpa'_eval, ← hpb'_eval]
      by_cases hab_lt : a < b
      · have hcell := (all_range_iff cert.base.sites.size _).mp hrow.2 b hb
        rw [if_pos hab_lt] at hcell
        have hcond :
            ((icert.cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color ==
              (icert.cert.base.sites.getD b ⟨Q2.zero, Q.zero, 0⟩).color) = true ∧
            ((icert.cert.clusterMeta.getD a ⟨0, 0, 0⟩).clusterId ==
              (icert.cert.clusterMeta.getD b ⟨0, 0, 0⟩).clusterId) = true := by
          simp only [beq_iff_eq]; exact ⟨hcol_eq, hcid_ab⟩
        rw [if_pos hcond] at hcell
        have hq := (all_list_iff _ _).mp ((all_list_iff _ _).mp hcell pa' hpa') pb' hpb'
        rw [show (icert.cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color = cColor from hcol_ab] at hq
        exact evalQ_distSq_lt_of_qDistSqLt hpa'_den hpb'_den hdSqDiam_den hq
      · have hab_eq : a = b := by omega
        subst hab_eq
        have hself := hrow.1
        rw [show (icert.cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color = cColor from hcol_ab] at hself
        exact checkListPairsLt_sound (shiftedPts.getD a []) dSqDiamQ hdSqDiam_den hdSqDiam_pos
          (hshifted_den a ha) hself pa' hpa' pb' hpb'
    let cx := cert.base.cells.getD ix ⟨Q2.zero, #[]⟩
    let cy := cert.base.cells.getD jy ⟨Q2.zero, #[]⟩
    have hmem_x := cell_pts_mem ix hix_lt tx htx
    have hmem_y := cell_pts_mem jy hjy_lt ty hty
    have hzx_sh : addR2 zx sh_ix =
        addR2 (smulR2 αx (addR2 (evalQ2 cx.origin) sh_ix))
              (addR2 (smulR2 βx (addR2 (evalQ2 (cx.edges.getD tx ⟨Q2.zero, []⟩).v) sh_ix))
                     (smulR2 γx (addR2 (evalQ2 (cx.edges.getD ((tx + 1) % cx.edges.size) ⟨Q2.zero, []⟩).v) sh_ix))) := by
      rw [hzx_tri]; exact addR2_conv3 αx βx γx _ _ _ sh_ix hsumx
    have hzy_sh : addR2 zy sh_jy =
        addR2 (smulR2 αy (addR2 (evalQ2 cy.origin) sh_jy))
              (addR2 (smulR2 βy (addR2 (evalQ2 (cy.edges.getD ty ⟨Q2.zero, []⟩).v) sh_jy))
                     (smulR2 γy (addR2 (evalQ2 (cy.edges.getD ((ty + 1) % cy.edges.size) ⟨Q2.zero, []⟩).v) sh_jy))) := by
      rw [hzy_tri]; exact addR2_conv3 αy βy γy _ _ _ sh_jy hsumy
    rw [hzx_sh, hzy_sh]
    by_cases hix_jy : ix ≤ jy
    · have hlt_fn := fun pa pb hpa hpb =>
        hsh_pair_lt ix jy hix_lt hjy_lt hix_jy rfl hcol_same hcid_eq pa pb hpa hpb
      have hlt_dist := distSqR_conv3_pair_lt αx βx γx αy βy γy _ _ _ _ _ _ dSqDiamR
        hαx hβx hγx hsumx hαy hβy hγy hsumy
        (hlt_fn _ _ hmem_x.1 hmem_y.1) (hlt_fn _ _ hmem_x.1 hmem_y.2.1) (hlt_fn _ _ hmem_x.1 hmem_y.2.2)
        (hlt_fn _ _ hmem_x.2.1 hmem_y.1) (hlt_fn _ _ hmem_x.2.1 hmem_y.2.1) (hlt_fn _ _ hmem_x.2.1 hmem_y.2.2)
        (hlt_fn _ _ hmem_x.2.2 hmem_y.1) (hlt_fn _ _ hmem_x.2.2 hmem_y.2.1) (hlt_fn _ _ hmem_x.2.2 hmem_y.2.2)
      exact ne_of_lt_r (lt_of_lt_of_le_r hlt_dist hdiam_le_target)
    · have hjy_ix : jy ≤ ix := by omega
      have hlt_fn : ∀ pa pb, pa ∈ cellPts cx → pb ∈ cellPts cy →
          distSqR (addR2 (evalQ2 (R := R) pa) sh_ix) (addR2 (evalQ2 (R := R) pb) sh_jy) < dSqDiamR := by
        intro pa pb hpa hpb
        rw [distSqR_comm]
        exact hsh_pair_lt jy ix hjy_lt hix_lt hjy_ix hcol_same.symm hcol_same.symm hcid_eq.symm pb pa hpb hpa
      have hlt_dist := distSqR_conv3_pair_lt αx βx γx αy βy γy _ _ _ _ _ _ dSqDiamR
        hαx hβx hγx hsumx hαy hβy hγy hsumy
        (hlt_fn _ _ hmem_x.1 hmem_y.1) (hlt_fn _ _ hmem_x.1 hmem_y.2.1) (hlt_fn _ _ hmem_x.1 hmem_y.2.2)
        (hlt_fn _ _ hmem_x.2.1 hmem_y.1) (hlt_fn _ _ hmem_x.2.1 hmem_y.2.1) (hlt_fn _ _ hmem_x.2.1 hmem_y.2.2)
        (hlt_fn _ _ hmem_x.2.2 hmem_y.1) (hlt_fn _ _ hmem_x.2.2 hmem_y.2.1) (hlt_fn _ _ hmem_x.2.2 hmem_y.2.2)
      exact ne_of_lt_r (lt_of_lt_of_le_r hlt_dist hdiam_le_target)

  · by_cases ht_box : -(cert.base.rGap : Int) ≤ t1 ∧ t1 ≤ (cert.base.rGap : Int) ∧
        -(cert.base.rGap : Int) ≤ t2 ∧ t2 ≤ (cert.base.rGap : Int)
    · let allHPs := (Array.range cert.base.sites.size).map fun i => cellEdgeHPs (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)
      have sep_sound : ∀ (a b : Nat) (u1 u2 : Int) (za zb : R × R)
          (ha : a < cert.base.sites.size) (hb : b < cert.base.sites.size)
          (hza_edges : ∀ idx < (cert.base.cells.getD a ⟨Q2.zero, #[]⟩).edges.size,
            dotR (evalQ2 (edgeHP (cert.base.cells.getD a ⟨Q2.zero, #[]⟩) idx).1) za ≤
              evalQ (edgeHP (cert.base.cells.getD a ⟨Q2.zero, #[]⟩) idx).2)
          (hzb_edges : ∀ idx < (cert.base.cells.getD b ⟨Q2.zero, #[]⟩).edges.size,
            dotR (evalQ2 (edgeHP (cert.base.cells.getD b ⟨Q2.zero, #[]⟩) idx).1) zb ≤
              evalQ (edgeHP (cert.base.cells.getD b ⟨Q2.zero, #[]⟩) idx).2)
          (hmem_req : (a, b, u1, u2) ∈ requiredClusterPairsForSite cert a)
          (hcol_ab : (cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color = cColor),
          dSqSepR < distSqR za (addR2 zb (cert.base.matA.mulR (ofIntR u1, ofIntR u2))) := by
        intro a b u1 u2 za zb ha hb hza_edges hzb_edges hmem_req hcol_ab
        have ha_seps := hSeps_ok a ha
        obtain ⟨sep, _, rfl, rfl, rfl, rfl, hsep1⟩ :=
          checkClusterSepsSiteListFast_mem cert allHPs _ _ ha_seps hmem_req
        unfold checkClusterSepOneFast at hsep1
        simp only [natBeq_eq, intBeqFast_eq, q2PosDenF_eq, qPosDenF_eq, qSubF_eq, q2DotF_eq,
                   q2NegF_eq, q2NormSqF_eq, qLtF_eq, qMulF_eq, matMulQ2F_eq,
                   checkFarkasArrFast_eq, Bool.and_eq_true] at hsep1
        have hn_den : Q2.posDen sep.n = true := hsep1.1.1.1.2.1.1
        have hl_den : Q.posDen sep.lVal = true := hsep1.1.1.1.2.1.2
        have hu_den : Q.posDen sep.uVal = true := hsep1.1.1.1.2.2
        have hfi := hsep1.1.1.2
        have hfj := hsep1.1.2
        have hlu_q := hsep1.2.1.1
        have hn2_q := hsep1.2.1.2
        have hgap_q := hsep1.2.2
        let ca := cert.base.cells.getD sep.i ⟨Q2.zero, #[]⟩
        let cb := cert.base.cells.getD sep.j ⟨Q2.zero, #[]⟩
        have hverts_a : ∀ t < ca.edges.size, Q2.posDen (ca.edges.getD t ⟨Q2.zero, []⟩).v = true := by
          have hca := hCells_all sep.i ha; unfold checkClusterCell at hca
          simp only [Bool.and_eq_true] at hca
          have hvis := hca.1.1.1.2; unfold checkCellVerts at hvis; exact (all_range_iff _ _).mp hvis
        have hverts_b : ∀ t < cb.edges.size, Q2.posDen (cb.edges.getD t ⟨Q2.zero, []⟩).v = true := by
          have hcb := hCells_all sep.j hb; unfold checkClusterCell at hcb
          simp only [Bool.and_eq_true] at hcb
          have hvis := hcb.1.1.1.2; unfold checkCellVerts at hvis; exact (all_range_iff _ _).mp hvis
        have hhps_a : allHPs.getD sep.i #[] = cellEdgeHPs ca :=
          arr_map_range_getD cert.base.sites.size (fun i => cellEdgeHPs (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) #[] ha
        have hhps_b : allHPs.getD sep.j #[] = cellEdgeHPs cb :=
          arr_map_range_getD cert.base.sites.size (fun i => cellEdgeHPs (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) #[] hb
        have hdot_za : dotR (evalQ2 sep.n) za ≤ evalQ sep.lVal := by
          rw [hhps_a] at hfi
          exact farkasArr_sound (cellEdgeHPs ca) sep.farkasI sep.n sep.lVal
            (fun idx hidx => by
              have hsz : idx < ca.edges.size := by simpa [cellEdgeHPs] using hidx
              unfold cellEdgeHPs
              rw [arr_map_range_getD ca.edges.size (edgeHP ca) (Q2.zero, Q.zero) hsz]
              exact edgeHP_posDen ca hverts_a idx)
            hfi hn_den hl_den za
            (fun idx hidx => by
              have hsz : idx < ca.edges.size := by simpa [cellEdgeHPs] using hidx
              unfold cellEdgeHPs
              rw [arr_map_range_getD ca.edges.size (edgeHP ca) (Q2.zero, Q.zero) hsz]
              exact hza_edges idx hsz)
        let atQ := cert.base.matA.mulQ2 (Q2.ofInt sep.t1 sep.t2)
        have hat_den : Q2.posDen atQ = true :=
          posDen_Q2_add (posDen_Q2_smul (posDen_Q_ofInt _) hv1_den) (posDen_Q2_smul (posDen_Q_ofInt _) hv2_den)
        have hrhs_den := posDen_sub (posDen_Q2_dot hn_den hat_den) hu_den
        have hneg_n_den : Q2.posDen (Q2.neg sep.n) = true := by
          simp only [Q2.posDen, Bool.and_eq_true] at hn_den ⊢; exact ⟨posDen_neg hn_den.1, posDen_neg hn_den.2⟩
        have hdot_zb : dotR (evalQ2 (Q2.neg sep.n)) zb ≤ evalQ (Q.sub (Q2.dot sep.n atQ) sep.uVal) := by
          rw [hhps_b] at hfj
          exact farkasArr_sound (cellEdgeHPs cb) sep.farkasJ (Q2.neg sep.n) (Q.sub (Q2.dot sep.n atQ) sep.uVal)
            (fun idx hidx => by
              have hsz : idx < cb.edges.size := by simpa [cellEdgeHPs] using hidx
              unfold cellEdgeHPs
              rw [arr_map_range_getD cb.edges.size (edgeHP cb) (Q2.zero, Q.zero) hsz]
              exact edgeHP_posDen cb hverts_b idx)
            hfj hneg_n_den hrhs_den zb
            (fun idx hidx => by
              have hsz : idx < cb.edges.size := by simpa [cellEdgeHPs] using hidx
              unfold cellEdgeHPs
              rw [arr_map_range_getD cb.edges.size (edgeHP cb) (Q2.zero, Q.zero) hsz]
              exact hzb_edges idx hsz)
        have hdot_zb' : evalQ sep.uVal ≤
            dotR (evalQ2 sep.n) (addR2 zb (cert.base.matA.mulR (ofIntR sep.t1, ofIntR sep.t2))) := by
          rw [evalQ2_neg, evalQ_sub (posDen_iff.mp (posDen_Q2_dot hn_den hat_den)) (posDen_iff.mp hu_den),
              evalQ_dot hn_den hat_den, mat2Q_evalQ2_mulQ2 hA_pos (posDen_Q2_ofInt _ _)] at hdot_zb
          have hat_eq : evalQ2 (R := R) (Q2.ofInt sep.t1 sep.t2) = (ofIntR sep.t1, ofIntR sep.t2) :=
            Prod.ext (evalQ_ofInt sep.t1) (evalQ_ofInt sep.t2)
          rw [hat_eq] at hdot_zb
          have hlin : dotR (evalQ2 sep.n) (addR2 zb (cert.base.matA.mulR (ofIntR sep.t1, ofIntR sep.t2))) =
              dotR (evalQ2 sep.n) (cert.base.matA.mulR (ofIntR sep.t1, ofIntR sep.t2)) -
              dotR (negR2 (evalQ2 sep.n)) zb := by
            simp only [dotR, addR2, negR2, left_distrib_r, sub_eq_add_neg_r, neg_add_r, neg_mul_r, neg_neg_r]; ac_rfl
          rw [hlin]
          have hsub := sub_nonneg_of_le_r hdot_zb
          have heq : dotR (evalQ2 sep.n) (cert.base.matA.mulR (ofIntR sep.t1, ofIntR sep.t2)) -
              evalQ sep.uVal - dotR (negR2 (evalQ2 sep.n)) zb =
              (dotR (evalQ2 sep.n) (cert.base.matA.mulR (ofIntR sep.t1, ofIntR sep.t2)) -
               dotR (negR2 (evalQ2 sep.n)) zb) - evalQ sep.uVal := by
            simp only [sub_eq_add_neg_r]; ac_rfl
          rw [heq] at hsub; exact le_of_sub_nonneg_r hsub
        have hluR := evalQ_lt_of_lt (R := R) (posDen_iff.mp hl_den) (posDen_iff.mp hu_den) hlu_q
        have hnSq_den := posDen_Q2_normSq hn_den
        have hn2R : (0 : R) < normSqR (evalQ2 sep.n) := by
          have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hnSq_den) hn2_q
          rwa [evalQ_zero, evalQ_normSq hn_den] at this
        have hgapR : dSqSepR * normSqR (evalQ2 sep.n) <
            (evalQ sep.uVal - evalQ sep.lVal) * (evalQ sep.uVal - evalQ sep.lVal) := by
          have hdelta_den := posDen_sub hu_den hl_den
          have hdsq_eq_sep : dSqSepQ = cert.base.dSqByColor.getD
              (cert.base.sites.getD sep.i ⟨Q2.zero, Q.zero, 0⟩).color Q.zero := by
            dsimp only [dSqSepQ]; rw [hcol_ab]
          rw [← hdsq_eq_sep] at hgap_q
          have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_mul hd_ok.1 hnSq_den))
            (posDen_iff.mp (posDen_mul hdelta_den hdelta_den)) hgap_q
          rw [evalQ_mul (posDen_iff.mp hd_ok.1) (posDen_iff.mp hnSq_den),
              evalQ_mul (posDen_iff.mp hdelta_den) (posDen_iff.mp hdelta_den),
              evalQ_sub (posDen_iff.mp hu_den) (posDen_iff.mp hl_den), evalQ_normSq hn_den] at hlt
          exact hlt
        exact sep_distSq_gt (evalQ2 sep.n) za _ (evalQ sep.lVal) (evalQ sep.uVal) dSqSepR
          hdot_za hdot_zb' hluR hn2R hgapR
      by_cases hord : ix < jy ∨ (ix = jy ∧ ¬ (t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0)))
      · have hij : ix ≤ jy := by
          cases hord with | inl h => exact Nat.le_of_lt h | inr h => exact Nat.le_of_eq h.1
        have hne : ¬ (ix = jy ∧ (t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0))) := by
          intro ⟨heq, hor⟩; cases hord with | inl hlt => omega | inr h => exact h.2 hor
        have hdiff_b : sameClusterDiff cert ix jy t1 t2 = false := by
          unfold sameClusterDiff
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          by_cases hc : mi.clusterId = mj.clusterId
          · by_cases ht1c : t1 = mj.shift1 - mi.shift1
            · exact Or.inr (fun ht2c => hsame_clust ⟨hc, ht1c, ht2c⟩)
            · exact Or.inl (Or.inr ht1c)
          · exact Or.inl (Or.inl (Or.inr hc))
        have hmem := requiredClusterPairsForSite_mem (cert := cert) hjy_lt hij hcol_same
          ⟨ht_box.1, ht_box.2.1⟩ ⟨ht_box.2.2.1, ht_box.2.2.2⟩ hne hdiff_b
        have hgt := sep_sound ix jy t1 t2 zx zy hix_lt hjy_lt hzx_edges hzy_edges hmem rfl
        rw [← hdist_xy_shift] at hgt
        exact ne_of_gt_r (lt_of_le_of_lt_r htarget_le_sep hgt)
      · have hji : jy ≤ ix := by by_cases h : ix < jy; exact absurd (Or.inl h) hord; omega
        have hne_swap : ¬ (jy = ix ∧ (-t1 < 0 ∨ (-t1 = 0 ∧ -t2 ≤ 0))) := by
          intro ⟨hji_eq, hneg⟩
          have hij_eq : ix = jy := hji_eq.symm
          have ht_or : t1 < 0 ∨ (t1 = 0 ∧ t2 ≤ 0) :=
            Classical.byContradiction (fun hn => hord (Or.inr ⟨hij_eq, hn⟩))
          have hnz_t : ¬ (t1 = 0 ∧ t2 = 0) := by
            intro ⟨h1, h2⟩
            have hm_eq : mi = mj := by simp [mi, mj, hij_eq]
            exact hsame_clust ⟨congrArg ClusterMeta.clusterId hm_eq, by rw [hm_eq]; omega, by rw [hm_eq]; omega⟩
          omega
        have hdiff_b : sameClusterDiff cert jy ix (-t1) (-t2) = false := by
          unfold sameClusterDiff
          change ((cert.base.sites.getD jy ⟨Q2.zero, Q.zero, 0⟩).color ==
                (cert.base.sites.getD ix ⟨Q2.zero, Q.zero, 0⟩).color &&
              mj.clusterId == mi.clusterId &&
              -t1 == mi.shift1 - mj.shift1 && -t2 == mi.shift2 - mj.shift2) = false
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          by_cases hc : mj.clusterId = mi.clusterId
          · by_cases ht1c : -t1 = mi.shift1 - mj.shift1
            · exact Or.inr (fun ht2c => hsame_clust ⟨hc.symm, by omega, by omega⟩)
            · exact Or.inl (Or.inr ht1c)
          · exact Or.inl (Or.inl (Or.inr hc))
        have hmem := requiredClusterPairsForSite_mem (cert := cert) hix_lt hji hcol_same.symm
          ⟨by have := ht_box.1; have := ht_box.2.1; omega,
           by have := ht_box.1; have := ht_box.2.1; omega⟩
          ⟨by have := ht_box.2.2.1; have := ht_box.2.2.2; omega,
           by have := ht_box.2.2.1; have := ht_box.2.2.2; omega⟩
          hne_swap hdiff_b
        have hgt := sep_sound jy ix (-t1) (-t2) zy zx hjy_lt hix_lt hzy_edges hzx_edges hmem hcol_same.symm
        have hswap_dist : distSqR zy (addR2 zx (cert.base.matA.mulR (ofIntR (-t1), ofIntR (-t2)))) =
            distSqR zx (addR2 zy (cert.base.matA.mulR (ofIntR t1, ofIntR t2))) := by
          have hmneg : cert.base.matA.mulR (ofIntR (R := R) (-t1), ofIntR (-t2)) =
              negR2 (cert.base.matA.mulR (ofIntR t1, ofIntR t2)) := by
            simp only [Mat2Q.mulR, ofInt_neg_r, negR2, addR2, smulR2, neg_mul_r, neg_add_r]
          rw [hmneg]; simp only [distSqR, addR2, negR2]
          have hc : ∀ a b s : R, (b - (a + -s)) * (b - (a + -s)) = (a - (b + s)) * (a - (b + s)) := by
            intro a b s
            have hneg : b - (a + -s) = -(a - (b + s)) := by
              simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
            rw [hneg, neg_mul_neg_r]
          rw [hc zx.1 zy.1 _, hc zx.2 zy.2 _]
        rw [hswap_dist, ← hdist_xy_shift] at hgt
        exact ne_of_gt_r (lt_of_le_of_lt_r htarget_le_sep hgt)

    · have hsq_ge : (((cert.base.rGap + 1 : Nat) : Int)) * (((cert.base.rGap + 1 : Nat) : Int)) ≤ t1 * t1 + t2 * t2 := by
        have h1 : (cert.base.rGap : Int) + 1 ≤ t1 ∨ t1 ≤ -((cert.base.rGap : Int) + 1) ∨
            (cert.base.rGap : Int) + 1 ≤ t2 ∨ t2 ≤ -((cert.base.rGap : Int) + 1) := by omega
        have sq_mono : ∀ a b : Int, 0 ≤ a → a ≤ b → a * a ≤ b * b := fun a b ha hab =>
          Int.mul_le_mul hab hab ha (Int.le_trans ha hab)
        have hpos_r : (0 : Int) ≤ ((cert.base.rGap + 1 : Nat) : Int) := by omega
        rcases h1 with h | h | h | h
        · have hs := sq_mono _ _ hpos_r h; have := int_sq_nonneg t2; omega
        · have hs := sq_mono _ (-t1) hpos_r (by omega)
          have heq : (-t1) * (-t1) = t1 * t1 := Int.neg_mul_neg _ _
          have := int_sq_nonneg t2; omega
        · have hs := sq_mono _ _ hpos_r h; have := int_sq_nonneg t1; omega
        · have hs := sq_mono _ (-t2) hpos_r (by omega)
          have heq : (-t2) * (-t2) = t2 * t2 := Int.neg_mul_neg _ _
          have := int_sq_nonneg t1; omega
      have hsq_R : ofIntR (R := R) (((cert.base.rGap + 1 : Nat) : Int) * ((cert.base.rGap + 1 : Nat) : Int)) ≤
          ofIntR t1 * ofIntR t1 + ofIntR t2 * ofIntR t2 := by
        simpa [ofInt_add_r, ofInt_mul_r] using ofInt_le_r (R := R) hsq_ge
      have hlam_nonneg : (0 : R) ≤ evalQ cert.base.lambdaMin := by
        have hg := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hGram).1 |>.1
        exact le_of_lt_r (by
          have := evalQ_lt_of_lt (R := R) (by decide) (posDen_iff.mp hlam_pos) hg
          rwa [evalQ_zero] at this)
      let uShift := cert.base.matA.mulR (ofIntR (R := R) t1, ofIntR t2)
      have hu_lb : evalQ (R := R) cert.base.lambdaMin *
          ofIntR (((cert.base.rGap + 1 : Nat) : Int) * ((cert.base.rGap + 1 : Nat) : Int)) ≤ normSqR uShift :=
        le_trans_r (mul_le_mul_of_nonneg_left_r hlam_nonneg hsq_R) (hgram_R (ofIntR t1) (ofIntR t2))
      let vDiff := subR2 zx zy
      have hbSq_nonneg : (0 : R) ≤ bSqR := by
        have := evalQ_le_of_le (R := R) (by decide) (posDen_iff.mp hd_ok.2.1) hd_ok.2.2.2
        rwa [evalQ_zero] at this
      have hv_ub : normSqR vDiff ≤ bSqR := by
        change distSqR zx zy ≤ bSqR
        have hspan_pair : ∀ (a b : Nat) (ha : a < cert.base.sites.size) (hb : b < cert.base.sites.size)
            (hab : a ≤ b)
            (hcol_a : (cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color = cColor)
            (hcol_eq : (cert.base.sites.getD a ⟨Q2.zero, Q.zero, 0⟩).color =
                       (cert.base.sites.getD b ⟨Q2.zero, Q.zero, 0⟩).color)
            (pa pb : Q2)
            (hpa : pa ∈ cellPts (cert.base.cells.getD a ⟨Q2.zero, #[]⟩))
            (hpb : pb ∈ cellPts (cert.base.cells.getD b ⟨Q2.zero, #[]⟩)),
            distSqR (evalQ2 (R := R) pa) (evalQ2 pb) ≤ bSqR := by
          intro a b ha hb hab hcol_a hcol_eq pa pb hpa hpb
          have hsp_a := (all_range_iff cert.base.sites.size _).mp hSpansHalf a ha
          simp only [Bool.and_eq_true] at hsp_a
          have hpa_raw : pa ∈ rawPts.getD a [] := by
            rwa [arr_map_range_getD cert.base.sites.size (fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) [] ha]
          have hpb_raw : pb ∈ rawPts.getD b [] := by
            rwa [arr_map_range_getD cert.base.sites.size (fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) [] hb]
          by_cases hab_lt : a < b
          · have hsp_ab := (all_range_iff cert.base.sites.size _).mp hsp_a.2 b hb
            rw [if_pos hab_lt, if_pos (beq_iff_eq.mpr hcol_eq)] at hsp_ab
            have hq := (all_list_iff _ _).mp ((all_list_iff _ _).mp hsp_ab pa hpa_raw) pb hpb_raw
            rw [hcol_a] at hq
            have had := cell_pts_den a ha pa hpa; have hbd := cell_pts_den b hb pb hpb
            exact evalQ_distSq_le_of_qDistSqLe had hbd hd_ok.2.1 hq
          · have hab_eq : a = b := by omega
            subst hab_eq
            have hself := hsp_a.1
            rw [hcol_a] at hself
            have hraw_den : ∀ q ∈ rawPts.getD a [], Q2.posDen q = true := by
              intro q hq
              rw [arr_map_range_getD cert.base.sites.size (fun i => cellPts (cert.base.cells.getD i ⟨Q2.zero, #[]⟩)) [] ha] at hq
              exact cell_pts_den a ha q hq
            exact checkListPairsLe_sound (rawPts.getD a []) bSqQ hd_ok.2.1 hbSq_nonneg hraw_den hself pa hpa_raw pb hpb_raw
        have hmem_x := cell_pts_mem ix hix_lt tx htx
        have hmem_y := cell_pts_mem jy hjy_lt ty hty
        rw [hzx_tri, hzy_tri]
        by_cases hix_jy : ix ≤ jy
        · have hfn := fun pa pb hpa hpb => hspan_pair ix jy hix_lt hjy_lt hix_jy rfl hcol_same pa pb hpa hpb
          exact distSqR_conv3_pair_le αx βx γx αy βy γy _ _ _ _ _ _ bSqR
            hαx hβx hγx hsumx hαy hβy hγy hsumy
            (hfn _ _ hmem_x.1 hmem_y.1) (hfn _ _ hmem_x.1 hmem_y.2.1) (hfn _ _ hmem_x.1 hmem_y.2.2)
            (hfn _ _ hmem_x.2.1 hmem_y.1) (hfn _ _ hmem_x.2.1 hmem_y.2.1) (hfn _ _ hmem_x.2.1 hmem_y.2.2)
            (hfn _ _ hmem_x.2.2 hmem_y.1) (hfn _ _ hmem_x.2.2 hmem_y.2.1) (hfn _ _ hmem_x.2.2 hmem_y.2.2)
        · have hjy_ix : jy ≤ ix := by omega
          have hfn : ∀ pa pb, pa ∈ cellPts (cert.base.cells.getD ix ⟨Q2.zero, #[]⟩) →
              pb ∈ cellPts (cert.base.cells.getD jy ⟨Q2.zero, #[]⟩) →
              distSqR (evalQ2 (R := R) pa) (evalQ2 pb) ≤ bSqR := by
            intro pa pb hpa hpb; rw [distSqR_comm]
            exact hspan_pair jy ix hjy_lt hix_lt hjy_ix hcol_same.symm hcol_same.symm pb pa hpb hpa
          exact distSqR_conv3_pair_le αx βx γx αy βy γy _ _ _ _ _ _ bSqR
            hαx hβx hγx hsumx hαy hβy hγy hsumy
            (hfn _ _ hmem_x.1 hmem_y.1) (hfn _ _ hmem_x.1 hmem_y.2.1) (hfn _ _ hmem_x.1 hmem_y.2.2)
            (hfn _ _ hmem_x.2.1 hmem_y.1) (hfn _ _ hmem_x.2.1 hmem_y.2.1) (hfn _ _ hmem_x.2.1 hmem_y.2.2)
            (hfn _ _ hmem_x.2.2 hmem_y.1) (hfn _ _ hmem_x.2.2 hmem_y.2.1) (hfn _ _ hmem_x.2.2 hmem_y.2.2)
      have hd_nonneg : (0 : R) ≤ dSqSepR := by
        have := evalQ_le_of_le (R := R) (by decide) (posDen_iff.mp hd_ok.1) hd_ok.2.2.1
        rwa [evalQ_zero] at this
      have hrg := hRGap_all cColor hcColor_lt
      simp only [Bool.and_eq_true] at hrg
      let rG1 : Int := ((cert.base.rGap + 1 : Nat) : Int)
      let uGapSq := Q.mul cert.base.lambdaMin (Q.ofInt (rG1 * rG1))
      have huGap_den := posDen_mul hlam_pos (posDen_Q_ofInt (rG1 * rG1))
      have hpos_gap : bSqR + dSqSepR < evalQ cert.base.lambdaMin * ofIntR (rG1 * rG1) := by
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp (posDen_add hd_ok.2.1 hd_ok.1))
          (posDen_iff.mp huGap_den) hrg.1
        rw [evalQ_add (posDen_iff.mp hd_ok.2.1) (posDen_iff.mp hd_ok.1),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt (rG1 * rG1))), evalQ_ofInt] at hlt
        exact hlt
      have hdisc_gap : ofIntR (R := R) 4 * bSqR * dSqSepR <
          (evalQ cert.base.lambdaMin * ofIntR (rG1 * rG1) - bSqR - dSqSepR) *
          (evalQ cert.base.lambdaMin * ofIntR (rG1 * rG1) - bSqR - dSqSepR) := by
        have h4d := posDen_mul (by decide : Q.posDen (Q.ofInt 4) = true) (posDen_mul hd_ok.2.1 hd_ok.1)
        have hsd := posDen_sub (posDen_sub huGap_den hd_ok.2.1) hd_ok.1
        have hlt := evalQ_lt_of_lt (R := R) (posDen_iff.mp h4d) (posDen_iff.mp (posDen_mul hsd hsd)) hrg.2
        rw [evalQ_mul (by decide : 0 < (Q.ofInt 4).den) (posDen_iff.mp (posDen_mul hd_ok.2.1 hd_ok.1)),
            evalQ_mul (posDen_iff.mp hd_ok.2.1) (posDen_iff.mp hd_ok.1), evalQ_ofInt,
            evalQ_mul (posDen_iff.mp hsd) (posDen_iff.mp hsd),
            evalQ_sub (posDen_iff.mp (posDen_sub huGap_den hd_ok.2.1)) (posDen_iff.mp hd_ok.1),
            evalQ_sub (posDen_iff.mp huGap_den) (posDen_iff.mp hd_ok.2.1),
            evalQ_mul (posDen_iff.mp hlam_pos) (posDen_iff.mp (posDen_Q_ofInt (rG1 * rG1))), evalQ_ofInt] at hlt
        rwa [mul_assoc_r (ofIntR 4)]
      have hgt_gap := normSq_sub_gt_of_bounds uShift vDiff
        (evalQ cert.base.lambdaMin * ofIntR (rG1 * rG1)) bSqR dSqSepR
        hu_lb hv_ub hd_nonneg hpos_gap hdisc_gap
      have hdist_eq_sub : distSqR x y = distSqR uShift vDiff := by
        rw [hdist_xy_shift, distSqR_comm]; simp only [distSqR, uShift, vDiff, addR2, subR2]
        have hc : ∀ a b s : R, b + s - a = s - (a - b) := by
          intro a b s; simp only [sub_eq_add_neg_r, neg_add_r, neg_neg_r]; ac_rfl
        rw [hc zx.1 zy.1 _, hc zx.2 zy.2 _]
      rw [hdist_eq_sub]
      exact ne_of_gt_r (lt_of_le_of_lt_r htarget_le_sep hgt_gap)

theorem interval_cluster_fin6_valid_of_cert (icert : IntervalClusterCert)
    (hcert : verifyIntervalClusterCert icert = true)
    (R : Type u) [ArchOrderedField R] (d : R)
    (hdLo : evalQ icert.dLo < d) (hdHi : d < evalQ icert.dHi) :
    ∃ color : R × R → Fin 6, ∀ x y : R × R, color x = color y →
      distSqR x y ≠ (if color x = 5 then d * d else ArchOrderedField.one) := by
  have hk : icert.cert.base.k = 6 := verifyIntervalClusterCert_k6 icert hcert
  letI : NeZero icert.cert.base.k := ⟨by rw [hk]; decide⟩
  let color : R × R → Fin 6 := fun x => Fin.cast hk (powerColoring icert.cert.base x)
  refine ⟨color, fun x y hsame => ?_⟩
  have hsame' : powerColoring icert.cert.base x = powerColoring icert.cert.base y := by
    apply Fin.ext
    simpa [color] using congrArg Fin.val hsame
  have hval := interval_cluster_coloring_valid_of_cert icert hcert R d hdLo hdHi x y hsame'
  have h5_iff : color x = 5 ↔ (powerColoring icert.cert.base x).1 = 5 := by
    constructor
    · intro h; simpa [color] using congrArg Fin.val h
    · intro h; apply Fin.ext; simpa [color] using h
  by_cases hc5 : color x = 5
  · have hc5' : (powerColoring icert.cert.base x).1 = 5 := h5_iff.mp hc5
    rw [if_pos hc5]
    rw [if_pos hc5'] at hval
    exact hval
  · have hc5' : (powerColoring icert.cert.base x).1 ≠ 5 := fun h => hc5 (h5_iff.mpr h)
    rw [if_neg hc5]
    rw [if_neg hc5'] at hval
    exact hval

theorem evalQ_lt_of_qlt {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true)
    (h : Q.lt a b = true) : evalQ (R := R) a < evalQ b :=
  evalQ_lt_of_lt (posDen_iff.mp ha) (posDen_iff.mp hb) h

theorem evalQ_le_of_qle {a b : Q} (ha : Q.posDen a = true) (hb : Q.posDen b = true)
    (h : Q.le a b = true) : evalQ (R := R) a ≤ evalQ b :=
  evalQ_le_of_le (posDen_iff.mp ha) (posDen_iff.mp hb) h

theorem lt_of_lt_of_qle {x : R} {a b : Q} (hx : x < evalQ a)
    (ha : Q.posDen a = true) (hb : Q.posDen b = true) (h : Q.le a b = true) :
    x < evalQ b :=
  lt_of_lt_of_le_r hx (evalQ_le_of_qle ha hb h)

theorem lt_of_qle_of_lt {x : R} {a b : Q}
    (ha : Q.posDen a = true) (hb : Q.posDen b = true) (h : Q.le a b = true) (hx : evalQ b < x) :
    evalQ a < x :=
  lt_of_le_of_lt_r (evalQ_le_of_qle ha hb h) hx

end Soundness

/-! ## Finite Overlapping Open-Interval Chain Cover -/

def chainLinksOk : List (Q × Q) → Bool
  | [] => false
  | [(lo, hi)] => Q.posDen lo && Q.posDen hi && Q.lt lo hi
  | (lo1, hi1) :: (lo2, hi2) :: rest =>
    Q.posDen lo1 && Q.posDen hi1 && Q.lt lo1 hi1 && Q.lt lo2 hi1 &&
    chainLinksOk ((lo2, hi2) :: rest)

section ChainCover

open scoped HadwigerNelson.PeriodicColoring

private theorem chainLinksOk_head_posDen {lo1 hi1 lo2 hi2 : Q} {rest : List (Q × Q)}
    (h : chainLinksOk ((lo1, hi1) :: (lo2, hi2) :: rest) = true) :
    Q.posDen lo2 = true := by
  unfold chainLinksOk at h
  simp only [Bool.and_eq_true] at h
  cases rest with
  | nil =>
    have h2 := h.2
    unfold chainLinksOk at h2
    simp only [Bool.and_eq_true] at h2
    exact h2.1.1
  | cons p ps =>
    have h2 := h.2
    unfold chainLinksOk at h2
    simp only [Bool.and_eq_true] at h2
    exact h2.1.1.1.1

theorem interval_chain_cover {R : Type u} [ArchOrderedField R] {α : Type v}
    (first : Q × Q × α) (rest : List (Q × Q × α))
    (hlinks : chainLinksOk ((first.1, first.2.1) :: rest.map (fun x => (x.1, x.2.1))) = true)
    (d : R)
    (hdLo : evalQ first.1 < d)
    (hdHi : d < evalQ ((first :: rest).getLast (List.cons_ne_nil first rest)).2.1) :
    ∃ entry ∈ first :: rest, evalQ entry.1 < d ∧ d < evalQ entry.2.1 := by
  induction rest generalizing first with
  | nil =>
    exact ⟨first, by simp, hdLo, hdHi⟩
  | cons second tail ih =>
    have hlinks' := hlinks
    simp only [List.map_cons] at hlinks'
    unfold chainLinksOk at hlinks'
    simp only [Bool.and_eq_true] at hlinks'
    have h_hi1_den : Q.posDen first.2.1 = true := hlinks'.1.1.1.2
    have h_lo2_den : Q.posDen second.1 = true := chainLinksOk_head_posDen hlinks
    have h_overlap : evalQ (R := R) second.1 < evalQ first.2.1 :=
      evalQ_lt_of_qlt h_lo2_den h_hi1_den hlinks'.1.2
    have hlt_or_le : d < evalQ first.2.1 ∨ ArchOrderedField.le (evalQ first.2.1) d := by
      cases ArchOrderedField.le_total (evalQ first.2.1) d with
      | inl hle => exact Or.inr hle
      | inr hle =>
        by_cases hnot : ArchOrderedField.le (evalQ first.2.1) d
        · exact Or.inr hnot
        · exact Or.inl ((ArchOrderedField.lt_iff_le_not_le d (evalQ first.2.1)).mpr ⟨hle, hnot⟩)
    cases hlt_or_le with
    | inl hd_lt_hi1 =>
      exact ⟨first, by simp, hdLo, hd_lt_hi1⟩
    | inr hhi1_le_d =>
      have hd_lo2 : evalQ second.1 < d := by
        have h_ov := (ArchOrderedField.lt_iff_le_not_le (evalQ (R := R) second.1) (evalQ first.2.1)).mp h_overlap
        exact (ArchOrderedField.lt_iff_le_not_le (evalQ (R := R) second.1) d).mpr
          ⟨ArchOrderedField.le_trans h_ov.1 hhi1_le_d, fun hle => h_ov.2 (ArchOrderedField.le_trans hhi1_le_d hle)⟩
      have hlast : ((first :: second :: tail).getLast (List.cons_ne_nil first (second :: tail))).2.1 =
          ((second :: tail).getLast (List.cons_ne_nil second tail)).2.1 := rfl
      rw [hlast] at hdHi
      obtain ⟨entry, hmem, hlo, hhi⟩ := ih second hlinks'.2 hd_lo2 hdHi
      exact ⟨entry, List.mem_cons_of_mem first hmem, hlo, hhi⟩

structure IntervalCertEntry where
  icert : IntervalClusterCert
  valid : verifyIntervalClusterCert icert = true

def certChainLinksOk (certs : List IntervalClusterCert) : Bool :=
  chainLinksOk (certs.map fun c => (c.dLo, c.dHi))

private theorem getLast_toTriple_dHi (first : IntervalCertEntry) (rest : List IntervalCertEntry) :
    (((first :: rest).map (fun e => (e.icert.dLo, e.icert.dHi, e))).getLast
      (by simp)).2.1 =
    ((first :: rest).getLast (List.cons_ne_nil first rest)).icert.dHi := by
  induction rest generalizing first with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem continuum_coloring_of_chain
    (first : IntervalCertEntry) (rest : List IntervalCertEntry)
    (hlinks : certChainLinksOk ((first :: rest).map IntervalCertEntry.icert) = true)
    (R : Type u) [ArchOrderedField R] (d : R)
    (hdLo : evalQ first.icert.dLo < d)
    (hdHi : d < evalQ ((first :: rest).getLast (List.cons_ne_nil first rest)).icert.dHi) :
    ∃ color : R × R → Fin 6, ∀ x y : R × R, color x = color y →
      distSqR x y ≠ (if color x = 5 then d * d else ArchOrderedField.one) := by
  let toTriple : IntervalCertEntry → Q × Q × IntervalCertEntry :=
    fun e => (e.icert.dLo, e.icert.dHi, e)
  have hlinks' : chainLinksOk
      (((toTriple first).1, (toTriple first).2.1) ::
        (rest.map toTriple).map (fun x => (x.1, x.2.1))) = true := by
    simpa [certChainLinksOk, toTriple, List.map_map, Function.comp] using hlinks
  have hlast : ((toTriple first :: rest.map toTriple).getLast
      (List.cons_ne_nil (toTriple first) (rest.map toTriple))).2.1 =
      ((first :: rest).getLast (List.cons_ne_nil first rest)).icert.dHi :=
    getLast_toTriple_dHi first rest
  obtain ⟨entry, hmem, hlo, hhi⟩ :=
    interval_chain_cover (toTriple first) (rest.map toTriple) hlinks' d hdLo (hlast ▸ hdHi)
  have hmem' : entry ∈ (first :: rest).map toTriple := hmem
  rw [List.mem_map] at hmem'
  obtain ⟨certEntry, _, rfl⟩ := hmem'
  exact interval_cluster_fin6_valid_of_cert certEntry.icert certEntry.valid R d hlo hhi

end ChainCover

end HadwigerNelson.ContinuumInterval
