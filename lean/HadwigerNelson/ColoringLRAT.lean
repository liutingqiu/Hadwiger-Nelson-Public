/-
Pure Lean 4 graph k-coloring CNF encoding, pinned-vertex forcing, and LRAT soundness.
Zero external dependencies, zero sorry.
-/

import Std.Sat.CNF
import Std.Tactic.BVDecide.LRAT

namespace HadwigerNelson.Coloring

open Std.Sat
open Std.Tactic.BVDecide.LRAT

def ValidColoring {n k : Nat} (col : Fin n → Fin k) (edges : List (Nat × Nat)) : Prop :=
  ∀ e ∈ edges, ∀ (hu : e.1 < n) (hv : e.2 < n), col ⟨e.1, hu⟩ ≠ col ⟨e.2, hv⟩

def vertexClause (k v : Nat) : CNF.Clause Nat :=
  (List.range k).map fun c => (v * k + c, true)

def edgeClauses (k : Nat) (e : Nat × Nat) : List (CNF.Clause Nat) :=
  (List.range k).map fun c => [(e.1 * k + c, false), (e.2 * k + c, false)]

def coloringCNF (n : Nat) (edges : List (Nat × Nat)) (k : Nat) : CNF Nat :=
  ((List.range n).map (vertexClause k)) ++ (edges.flatMap (edgeClauses k))

def pinnedCNF (n : Nat) (edges : List (Nat × Nat)) (k u v : Nat) : CNF Nat :=
  coloringCNF n edges k ++ [[(u * k, true)], [(v * k + 1, true)]]

private theorem clause_eval_of_mem {α : Type u} (a : α → Bool) {c : CNF.Clause α}
    {l : Literal α} (hl : l ∈ c) (hval : a l.1 = l.2) :
    CNF.Clause.eval a c = true := by
  induction c with
  | nil => contradiction
  | cons x xs ih =>
      simp only [List.mem_cons] at hl
      simp only [CNF.Clause.eval_cons, Bool.or_eq_true, beq_iff_eq]
      rcases hl with rfl | hxs
      · exact Or.inl hval
      · exact Or.inr (ih hxs)

private theorem cnf_eval_all {α : Type u} (a : α → Bool) (f : CNF α)
    (h : ∀ c ∈ f, CNF.Clause.eval a c = true) :
    CNF.eval a f = true := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
      simp only [CNF.eval_cons, Bool.and_eq_true]
      exact ⟨h c List.mem_cons_self, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

private theorem coloringCNF_eval_canonical {n k : Nat} (col : Fin n → Fin k)
    (edges : List (Nat × Nat)) (hkpos : 0 < k) (hvalid : ValidColoring col edges) :
    CNF.eval (fun x => let v := x / k; let c := x % k; if hv : v < n then (col ⟨v, hv⟩).val == c else false)
      (coloringCNF n edges k) = true := by
  let assign : Nat → Bool := fun x =>
    let v := x / k
    let c := x % k
    if hv : v < n then (col ⟨v, hv⟩).val == c else false
  apply cnf_eval_all
  intro cl hcl
  simp only [coloringCNF, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, hv, rfl⟩ | ⟨e, he, hcl_e⟩
  · let c := (col ⟨v, hv⟩).val
    have hc : c < k := (col ⟨v, hv⟩).isLt
    have hmem : (v * k + c, true) ∈ vertexClause k v := by
      simp only [vertexClause, List.mem_map, List.mem_range]
      exact ⟨c, hc, rfl⟩
    apply clause_eval_of_mem assign hmem
    have hdiv : (v * k + c) / k = v := by
      rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hc, Nat.add_zero]
    have hmod : (v * k + c) % k = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    simp only [assign, hdiv, hmod, hv, ↓reduceDIte, beq_iff_eq]
    rfl
  · simp only [edgeClauses, List.mem_map, List.mem_range] at hcl_e
    rcases hcl_e with ⟨c, hc, rfl⟩
    simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false,
               Bool.or_eq_true, beq_iff_eq]
    by_cases h1 : assign (e.1 * k + c) = false
    · exact Or.inl h1
    · right
      by_cases h2 : assign (e.2 * k + c) = false
      · exact h2
      · exfalso
        have h1t : assign (e.1 * k + c) = true := by
          cases h : assign (e.1 * k + c) <;> simp_all
        have h2t : assign (e.2 * k + c) = true := by
          cases h : assign (e.2 * k + c) <;> simp_all
        have hdiv1 : (e.1 * k + c) / k = e.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hc, Nat.add_zero]
        have hdiv2 : (e.2 * k + c) / k = e.2 := by
          rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hc, Nat.add_zero]
        have hmod1 : (e.1 * k + c) % k = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        have hmod2 : (e.2 * k + c) % k = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        dsimp only [assign] at h1t h2t
        rw [hdiv1, hmod1] at h1t
        rw [hdiv2, hmod2] at h2t
        split at h1t
        · rename_i hu
          split at h2t
          · rename_i hv
            simp only [beq_iff_eq] at h1t h2t
            have hcol_eq : col ⟨e.1, hu⟩ = col ⟨e.2, hv⟩ := Fin.ext (h1t.trans h2t.symm)
            exact hvalid e he hu hv hcol_eq
          · contradiction
        · contradiction

theorem coloringCNF_sat_of_valid {n k : Nat} (col : Fin n → Fin k) (edges : List (Nat × Nat))
    (hvalid : ValidColoring col edges) :
    ¬ (coloringCNF n edges k).Unsat := by
  intro hunsat
  have hkpos : 0 < k := by
    by_cases hn : n = 0
    · cases hn
      exact Nat.pos_of_ne_zero fun hk0 => by
        subst hk0
        have he : edges.flatMap (edgeClauses 0) = [] := by
          induction edges with
          | nil => rfl
          | cons _ _ ih => simp [edgeClauses, ih]
        have : coloringCNF 0 edges 0 = [] := by simp [coloringCNF, he]
        rw [this] at hunsat
        exact CNF.not_unsat_nil hunsat
    · have h0 : 0 < n := Nat.pos_of_ne_zero hn
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (col ⟨0, h0⟩).isLt
  have h_eval_true := coloringCNF_eval_canonical col edges hkpos hvalid
  exact Bool.false_ne_true ((hunsat _).symm.trans h_eval_true)

theorem not_colorable_of_lrat (n : Nat) (edges : List (Nat × Nat)) (k : Nat)
    (lratProof : Array IntAction)
    (hcheck : Std.Tactic.BVDecide.LRAT.check lratProof (coloringCNF n edges k) = true) :
    ¬ ∃ col : Fin n → Fin k, ValidColoring col edges := by
  intro ⟨col, hvalid⟩
  have hunsat : (coloringCNF n edges k).Unsat :=
    Std.Tactic.BVDecide.LRAT.check_sound lratProof (coloringCNF n edges k) hcheck
  exact coloringCNF_sat_of_valid col edges hvalid hunsat

private def swapFin {k : Nat} (a b x : Fin k) : Fin k :=
  if x = a then b else if x = b then a else x

private theorem swapFin_involutive {k : Nat} (a b x : Fin k) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

private theorem swapFin_injective {k : Nat} (a b : Fin k) {x y : Fin k}
    (h : swapFin a b x = swapFin a b y) : x = y := by
  have h2 := congrArg (swapFin a b) h
  rwa [swapFin_involutive, swapFin_involutive] at h2

private theorem swapFin_ne_of_ne {k : Nat} (a b x : Fin k) (ha : x ≠ a) (hb : x ≠ b) :
    swapFin a b x = x := by
  simp [swapFin, ha, hb]

private theorem swapFin_left {k : Nat} (a b : Fin k) : swapFin a b a = b := by
  simp [swapFin]

private theorem swapFin_right {k : Nat} (a b : Fin k) : swapFin a b b = a := by
  unfold swapFin
  by_cases hab : b = a
  · simp [hab]
  · simp [hab]

theorem same_color_of_pinned_lrat {n k u v : Nat} (edges : List (Nat × Nat))
    (hk : 2 ≤ k) (hu : u < n) (hv : v < n)
    (lratProof : Array IntAction)
    (hcheck : Std.Tactic.BVDecide.LRAT.check lratProof (pinnedCNF n edges k u v) = true) :
    ∀ col : Fin n → Fin k, ValidColoring col edges → col ⟨u, hu⟩ = col ⟨v, hv⟩ := by
  intro col hvalid
  by_cases heq : col ⟨u, hu⟩ = col ⟨v, hv⟩
  · exact heq
  · exfalso
    have hkpos : 0 < k := by omega
    have hk1 : 1 < k := by omega
    let c0 : Fin k := ⟨0, hkpos⟩
    let c1 : Fin k := ⟨1, hk1⟩
    let a := col ⟨u, hu⟩
    let b := col ⟨v, hv⟩
    let f1 : Fin k → Fin k := swapFin a c0
    let b' := f1 b
    let f2 : Fin k → Fin k := swapFin b' c1
    have hb'_ne_0 : b' ≠ c0 := by
      intro h0
      have : f1 b = f1 a := h0.trans (swapFin_left a c0).symm
      exact heq (swapFin_injective a c0 this).symm
    have h0_ne_1 : c0 ≠ c1 := by
      intro h
      have := congrArg Fin.val h
      simp [c0, c1] at this
    let col' : Fin n → Fin k := fun i => f2 (f1 (col i))
    have hcol'_u : col' ⟨u, hu⟩ = c0 := by
      dsimp [col', f1, f2, a]
      rw [swapFin_left, swapFin_ne_of_ne b' c1 c0 hb'_ne_0.symm h0_ne_1]
    have hcol'_v : col' ⟨v, hv⟩ = c1 := by
      dsimp [col', f1, f2, b', b]
      exact swapFin_left (f1 (col ⟨v, hv⟩)) c1
    have hvalid' : ValidColoring col' edges := by
      intro e he hu' hv' heq'
      apply hvalid e he hu' hv'
      exact swapFin_injective a c0 (swapFin_injective b' c1 heq')
    let assign : Nat → Bool := fun x =>
      let w := x / k
      let c := x % k
      if hw : w < n then (col' ⟨w, hw⟩).val == c else false
    have h1 := coloringCNF_eval_canonical col' edges hkpos hvalid'
    have h_pin_u : CNF.Clause.eval assign [(u * k, true)] = true := by
      have hdiv : (u * k) / k = u := Nat.mul_div_cancel u hkpos
      have hmod : (u * k) % k = 0 := Nat.mul_mod_left u k
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false, assign,
                 hdiv, hmod, hu, ↓reduceDIte, beq_iff_eq]
      have : (col' ⟨u, hu⟩).val = 0 := congrArg Fin.val hcol'_u
      exact this
    have h_pin_v : CNF.Clause.eval assign [(v * k + 1, true)] = true := by
      have hdiv : (v * k + 1) / k = v := by
        rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hk1, Nat.add_zero]
      have hmod : (v * k + 1) % k = 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk1]
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false, assign,
                 hdiv, hmod, hv, ↓reduceDIte, beq_iff_eq]
      have : (col' ⟨v, hv⟩).val = 1 := congrArg Fin.val hcol'_v
      exact this
    have hunsat : (pinnedCNF n edges k u v).Unsat :=
      Std.Tactic.BVDecide.LRAT.check_sound lratProof (pinnedCNF n edges k u v) hcheck
    have heval : CNF.eval assign (pinnedCNF n edges k u v) = true := by
      simp only [pinnedCNF, CNF.eval_append, CNF.eval_cons, CNF.eval_nil,
                 Bool.and_true, Bool.and_eq_true]
      exact ⟨h1, h_pin_u, h_pin_v⟩
    exact Bool.false_ne_true ((hunsat assign).symm.trans heval)

def checkEdgeMap (nY nG : Nat) (map : Array Nat) (edgesY edgesG : List (Nat × Nat)) : Bool :=
  map.size == nY &&
  (map.all fun x => x < nG) &&
  edgesY.all fun (a, b) =>
    if ha : a < map.size then
      if hb : b < map.size then
        let ma := map[a]
        let mb := map[b]
        edgesG.any fun (u, v) => (u == ma && v == mb) || (u == mb && v == ma)
      else false
    else false

private theorem map_lt_of_checkEdgeMap {nY nG : Nat} {map : Array Nat} {edgesY edgesG : List (Nat × Nat)}
    (hchk : checkEdgeMap nY nG map edgesY edgesG = true) {i : Nat} (hi : i < map.size) :
    map[i] < nG := by
  unfold checkEdgeMap at hchk
  simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hchk
  exact hchk.1.2 i hi

theorem valid_pullback_of_checkEdgeMap {nY nG k : Nat} (map : Array Nat)
    (edgesY edgesG : List (Nat × Nat))
    (hchk : checkEdgeMap nY nG map edgesY edgesG = true)
    (hsz : map.size = nY)
    (colG : Fin nG → Fin k) (hvalidG : ValidColoring colG edgesG) :
    ValidColoring
      (fun i : Fin nY =>
        colG ⟨map[i.val]'(by omega), map_lt_of_checkEdgeMap hchk (by omega)⟩)
      edgesY := by
  have hchk0 := hchk
  unfold checkEdgeMap at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hlt⟩, hedges⟩
  intro e he ha hb heq
  have ha' : e.1 < map.size := by omega
  have hb' : e.2 < map.size := by omega
  have hmem := hedges e he
  simp only [ha', hb', ↓reduceDIte, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
             beq_iff_eq] at hmem
  rcases hmem with ⟨⟨u, v⟩, huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hvalidG (map[e.1], map[e.2]) huv (hlt _ ha') (hlt _ hb') heq
  · exact hvalidG (map[e.2], map[e.1]) huv (hlt _ hb') (hlt _ ha') heq.symm

theorem no_4_coloring_of_isometric_double {nY nG uA vB : Nat}
    (edgesY edgesG : List (Nat × Nat))
    (huA : uA < nY) (hvB : vB < nY)
    (lratY : Array IntAction)
    (hY : Std.Tactic.BVDecide.LRAT.check lratY (pinnedCNF nY edgesY 4 uA vB) = true)
    (mapA mapB : Array Nat)
    (hmapA : checkEdgeMap nY nG mapA edgesY edgesG = true)
    (hmapB : checkEdgeMap nY nG mapB edgesY edgesG = true)
    (hszA : mapA.size = nY) (hszB : mapB.size = nY)
    (hShareA : mapA[uA]'(by omega) = mapB[uA]'(by omega))
    (hEdgeBB : (edgesG.any fun (u, v) =>
      let ba := mapA[vB]'(by omega)
      let bb := mapB[vB]'(by omega)
      (u == ba && v == bb) || (u == bb && v == ba)) = true) :
    ¬ ∃ colG : Fin nG → Fin 4, ValidColoring colG edgesG := by
  intro ⟨colG, hvalidG⟩
  have hvalidA := valid_pullback_of_checkEdgeMap mapA edgesY edgesG hmapA hszA colG hvalidG
  have hvalidB := valid_pullback_of_checkEdgeMap mapB edgesY edgesG hmapB hszB colG hvalidG
  have hEqA := same_color_of_pinned_lrat edgesY (by omega) huA hvB lratY hY _ hvalidA
  have hEqB := same_color_of_pinned_lrat edgesY (by omega) huA hvB lratY hY _ hvalidB
  have hSameA : (⟨mapA[uA]'(by omega), map_lt_of_checkEdgeMap hmapA (by omega)⟩ : Fin nG) =
      ⟨mapB[uA]'(by omega), map_lt_of_checkEdgeMap hmapB (by omega)⟩ := Fin.ext hShareA
  have hBa_eq_Bb :
      colG ⟨mapA[vB]'(by omega), map_lt_of_checkEdgeMap hmapA (by omega)⟩ =
      colG ⟨mapB[vB]'(by omega), map_lt_of_checkEdgeMap hmapB (by omega)⟩ := by
    calc
      colG ⟨mapA[vB]'(by omega), map_lt_of_checkEdgeMap hmapA (by omega)⟩
          = colG ⟨mapA[uA]'(by omega), map_lt_of_checkEdgeMap hmapA (by omega)⟩ := hEqA.symm
      _   = colG ⟨mapB[uA]'(by omega), map_lt_of_checkEdgeMap hmapB (by omega)⟩ := by rw [hSameA]
      _   = colG ⟨mapB[vB]'(by omega), map_lt_of_checkEdgeMap hmapB (by omega)⟩ := hEqB
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hEdgeBB
  rcases hEdgeBB with ⟨⟨u, v⟩, huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hvalidG (mapA[vB], mapB[vB]) huv
      (map_lt_of_checkEdgeMap hmapA (by omega)) (map_lt_of_checkEdgeMap hmapB (by omega)) hBa_eq_Bb
  · exact hvalidG (mapB[vB], mapA[vB]) huv
      (map_lt_of_checkEdgeMap hmapB (by omega)) (map_lt_of_checkEdgeMap hmapA (by omega)) hBa_eq_Bb.symm

/-! ### Pure List-based Computable RUP Checker (Zero Axioms, Kernel `decide` Compatible) -/

def litEval (a : Nat → Bool) (l : Int) : Bool :=
  if l > 0 then a (l.natAbs - 1)
  else if l < 0 then !(a (l.natAbs - 1))
  else false

private theorem litEval_neg_of_true {a : Nat → Bool} {l : Int} (hl : litEval a l = true) :
    litEval a (-l) = false := by
  unfold litEval at hl ⊢
  by_cases hp : l > 0
  · have hn1 : ¬(-l > 0) := by omega
    have hn2 : -l < 0 := by omega
    have habs : (-l).natAbs = l.natAbs := Int.natAbs_neg l
    simp only [hp, ↓reduceIte] at hl
    simp only [hn1, hn2, ↓reduceIte, habs, hl, Bool.not_true]
  · by_cases hn : l < 0
    · have hp2 : -l > 0 := by omega
      have habs : (-l).natAbs = l.natAbs := Int.natAbs_neg l
      simp only [hp, hn, ↓reduceIte] at hl
      simp only [hp2, ↓reduceIte, habs]
      cases hv : a (l.natAbs - 1) <;> simp_all
    · simp only [hp, hn, ↓reduceIte] at hl
      contradiction

private theorem litEval_neg_of_false_nz {a : Nat → Bool} {l : Int}
    (hnz : l ≠ 0) (hl : litEval a l = false) :
    litEval a (-l) = true := by
  unfold litEval at hl ⊢
  by_cases hp : l > 0
  · have hn1 : ¬(-l > 0) := by omega
    have hn2 : -l < 0 := by omega
    have habs : (-l).natAbs = l.natAbs := Int.natAbs_neg l
    simp only [hp, ↓reduceIte] at hl
    simp only [hn1, hn2, ↓reduceIte, habs, hl, Bool.not_false]
  · have hn : l < 0 := by omega
    have hp2 : -l > 0 := by omega
    have habs : (-l).natAbs = l.natAbs := Int.natAbs_neg l
    simp only [hp, hn, ↓reduceIte] at hl
    simp only [hp2, ↓reduceIte, habs]
    cases hv : a (l.natAbs - 1) <;> simp_all

def clEval (a : Nat → Bool) (c : List Int) : Bool :=
  c.any (litEval a)

def fEval (a : Nat → Bool) (f : List (Nat × List Int)) : Bool :=
  f.all fun (_, c) => clEval a c

def findClause (id : Nat) : List (Nat × List Int) → Option (List Int)
  | [] => none
  | (i, c) :: rest => if i == id then some c else findClause id rest

private theorem clEval_of_findClause {a : Nat → Bool} {f : List (Nat × List Int)}
    {id : Nat} {c : List Int} (hf : fEval a f = true) (hfind : findClause id f = some c) :
    clEval a c = true := by
  induction f with
  | nil => simp [findClause] at hfind
  | cons x xs ih =>
      rcases x with ⟨i, cx⟩
      simp only [fEval, List.all_cons, Bool.and_eq_true] at hf
      unfold findClause at hfind
      by_cases heq : (i == id) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        exact hf.1
      · have hne : (i == id) = false := Bool.eq_false_iff.mpr heq
        simp only [hne] at hfind
        exact ih hf.2 hfind

def checkHints (f : List (Nat × List Int)) (u : List Int) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match findClause hid f with
    | none => false
    | some c =>
      let rem := c.filter fun l => !(u.contains (-l))
      match rem with
      | [] => true
      | [l] => checkHints f (l :: u) rest
      | _ => false

private theorem clEval_true_of_filter_false {a : Nat → Bool} {u : List Int}
    (hu : ∀ x ∈ u, litEval a x = true) :
    ∀ {c : List Int}, (c.filter fun l => !(u.contains (-l))) = [] → clEval a c = true → False := by
  intro c hfilt hcl
  simp only [clEval, List.any_eq_true] at hcl
  rcases hcl with ⟨l, hl_mem, hl_true⟩
  have hnot : (u.contains (-l)) = true := by
    by_cases huc : u.contains (-l) = true
    · exact huc
    · have hfalse : (!(u.contains (-l))) = true := by
        cases h : u.contains (-l) <;> simp_all
      have hmem_filt : l ∈ (c.filter fun x => !(u.contains (-x))) :=
        List.mem_filter.mpr ⟨hl_mem, hfalse⟩
      rw [hfilt] at hmem_filt
      contradiction
  have hmem_u : -l ∈ u := List.mem_of_elem_eq_true hnot
  have hneg := hu (-l) hmem_u
  rw [litEval_neg_of_true hl_true] at hneg
  contradiction

private theorem lit_true_of_filter_singleton {a : Nat → Bool} {u : List Int}
    (hu : ∀ x ∈ u, litEval a x = true) :
    ∀ {c : List Int} {l : Int},
      (c.filter fun x => !(u.contains (-x))) = [l] → clEval a c = true → litEval a l = true := by
  intro c l hfilt hcl
  simp only [clEval, List.any_eq_true] at hcl
  rcases hcl with ⟨x, hx_mem, hx_true⟩
  by_cases huc : u.contains (-x) = true
  · have hneg := hu (-x) (List.mem_of_elem_eq_true huc)
    rw [litEval_neg_of_true hx_true] at hneg
    contradiction
  · have hfalse : (!(u.contains (-x))) = true := by
      cases h : u.contains (-x) <;> simp_all
    have hmem_filt : x ∈ (c.filter fun y => !(u.contains (-y))) :=
      List.mem_filter.mpr ⟨hx_mem, hfalse⟩
    rw [hfilt, List.mem_singleton] at hmem_filt
    rwa [← hmem_filt]

private theorem false_of_checkHints {a : Nat → Bool} {f : List (Nat × List Int)}
    (hf : fEval a f = true) :
    ∀ (hints : List Nat) (u : List Int),
      (∀ x ∈ u, litEval a x = true) → checkHints f u hints = true → False
  | [], _, _, h => by simp [checkHints] at h
  | hid :: rest, u, hu, h => by
    unfold checkHints at h
    cases hfind : findClause hid f with
    | none => simp [hfind] at h
    | some c =>
      simp only [hfind] at h
      have hc : clEval a c = true := clEval_of_findClause hf hfind
      cases hrem : (c.filter fun l => !(u.contains (-l))) with
      | nil => exact clEval_true_of_filter_false hu hrem hc
      | cons l ls =>
        cases ls with
        | nil =>
          simp only [hrem] at h
          have hl : litEval a l = true := lit_true_of_filter_singleton hu hrem hc
          have hu' : ∀ x ∈ l :: u, litEval a x = true := by
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hxs
            · exact hl
            · exact hu x hxs
          exact false_of_checkHints hf rest (l :: u) hu' h
        | cons _ _ =>
          simp only [hrem] at h
          contradiction

def runRup (f : List (Nat × List Int)) : List (Nat × List Int × List Nat) → Bool
  | [] => false
  | (id, c, hints) :: rest =>
    let u0 := (c.filter fun l => l != 0).map fun l => -l
    if checkHints f u0 hints then
      if c.isEmpty then true
      else runRup ((id, c) :: f) rest
    else false

theorem unsat_of_runRup :
    ∀ (steps : List (Nat × List Int × List Nat)) (f : List (Nat × List Int)),
      runRup f steps = true → ∀ a : Nat → Bool, fEval a f = false
  | [], _, h => by simp [runRup] at h
  | (id, c, hints) :: rest, f, h => by
    intro a
    by_cases hfa : fEval a f = false
    · exact hfa
    · exfalso
      have hfat : fEval a f = true := by cases hv : fEval a f <;> simp_all
      unfold runRup at h
      by_cases hchk : checkHints f ((c.filter fun l => l != 0).map fun l => -l) hints = true
      · simp only [hchk, ↓reduceIte] at h
        have hceval : clEval a c = true := by
          cases hc : clEval a c
          · exfalso
            have hu0 : ∀ x ∈ ((c.filter fun l => l != 0).map fun l => -l), litEval a x = true := by
              intro x hx
              simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hx
              rcases hx with ⟨l, ⟨hl, hnz⟩, rfl⟩
              have hl_false : litEval a l = false := by
                cases hlv : litEval a l
                · rfl
                · exfalso
                  have : c.any (litEval a) = true := List.any_eq_true.mpr ⟨l, hl, hlv⟩
                  change clEval a c = true at this
                  rw [hc] at this
                  contradiction
              exact litEval_neg_of_false_nz hnz hl_false
            exact false_of_checkHints hfat hints _ hu0 hchk
          · rfl
        by_cases hemp : c.isEmpty = true
        · have hc_nil : c = [] := List.isEmpty_iff.mp hemp
          subst hc_nil
          simp [clEval] at hceval
        · have hemp_f : c.isEmpty = false := Bool.eq_false_iff.mpr hemp
          simp only [hemp_f] at h
          have hrest := unsat_of_runRup rest ((id, c) :: f) h a
          have hf' : fEval a ((id, c) :: f) = true := by
            simp only [fEval, List.all_cons, Bool.and_eq_true]
            exact ⟨hceval, by simpa [fEval] using hfat⟩
          rw [hf'] at hrest
          contradiction
      · have hchk_f : checkHints f ((c.filter fun l => l != 0).map fun l => -l) hints = false :=
          Bool.eq_false_iff.mpr hchk
        simp only [hchk_f] at h
        contradiction

def cnfToIndexed (cnf : CNF Nat) : List (Nat × List Int) :=
  let rec go (i : Nat) : List (CNF.Clause Nat) → List (Nat × List Int)
    | [] => []
    | c :: cs =>
      let cl := c.map fun (v, b) => if b then Int.ofNat (v + 1) else -Int.ofNat (v + 1)
      (i, cl) :: go (i + 1) cs
  go 1 cnf

private theorem litEval_encode (a : Nat → Bool) (lit : Literal Nat) :
    litEval a (if lit.2 then Int.ofNat (lit.1 + 1) else -Int.ofNat (lit.1 + 1)) = (a lit.1 == lit.2) := by
  rcases lit with ⟨v, (_ | _)⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hn1 : ¬(-Int.ofNat (v + 1) > 0) := by
      have : Int.ofNat (v + 1) > 0 := Int.ofNat_pos.mpr (Nat.succ_pos v)
      omega
    have hn2 : -Int.ofNat (v + 1) < 0 := by
      have : Int.ofNat (v + 1) > 0 := Int.ofNat_pos.mpr (Nat.succ_pos v)
      omega
    have habs : (-Int.ofNat (v + 1)).natAbs = v + 1 := Int.natAbs_neg (Int.ofNat (v + 1))
    simp only [litEval, hn1, hn2, ↓reduceIte, habs, Nat.add_sub_cancel]
    cases a v <;> rfl
  · simp only [↓reduceIte]
    have hp : Int.ofNat (v + 1) > 0 := Int.ofNat_pos.mpr (Nat.succ_pos v)
    have habs : (Int.ofNat (v + 1)).natAbs = v + 1 := rfl
    simp only [litEval, hp, ↓reduceIte, habs, Nat.add_sub_cancel]
    cases a v <;> rfl

private theorem clEval_encode (a : Nat → Bool) (c : CNF.Clause Nat) :
    clEval a (c.map fun (v, b) => if b then Int.ofNat (v + 1) else -Int.ofNat (v + 1)) =
    CNF.Clause.eval a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [clEval, List.map_cons, List.any_cons, CNF.Clause.eval_cons]
      rw [litEval_encode]
      exact congrArg (fun b => (a l.1 == l.2) || b) ih

private theorem fEval_cnfToIndexed_go (a : Nat → Bool) (i : Nat) (cnf : CNF Nat) :
    fEval a (cnfToIndexed.go i cnf) = CNF.eval a cnf := by
  induction cnf generalizing i with
  | nil => rfl
  | cons c cs ih =>
      simp only [cnfToIndexed.go, fEval, List.all_cons, CNF.eval_cons]
      rw [clEval_encode]
      exact congrArg (fun b => CNF.Clause.eval a c && b) (ih (i + 1))

theorem cnf_unsat_of_runRup (cnf : CNF Nat) (steps : List (Nat × List Int × List Nat))
    (h : runRup (cnfToIndexed cnf) steps = true) : cnf.Unsat := by
  intro a
  have h1 := unsat_of_runRup steps (cnfToIndexed cnf) h a
  simpa [cnfToIndexed, fEval_cnfToIndexed_go] using h1

theorem not_colorable_of_pure_rup (n : Nat) (edges : List (Nat × Nat)) (k : Nat)
    (steps : List (Nat × List Int × List Nat))
    (h : runRup (cnfToIndexed (coloringCNF n edges k)) steps = true) :
    ¬ ∃ col : Fin n → Fin k, ValidColoring col edges := by
  intro ⟨col, hvalid⟩
  exact coloringCNF_sat_of_valid col edges hvalid (cnf_unsat_of_runRup _ steps h)

end HadwigerNelson.Coloring
