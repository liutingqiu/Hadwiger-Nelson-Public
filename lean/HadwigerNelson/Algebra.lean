/-
Exact multiquadratic algebraic coordinate arithmetic and unit-distance verification
in pure Lean 4 (zero external dependencies, zero sorry).
-/

namespace HadwigerNelson.Algebra

/-- Minimal commutative ring laws for generic algebraic soundness over any target ring R. -/
class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  ofInt : Int → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  ofInt_add : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m : Int, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one

namespace CommRing

variable {R : Type u} [CommRing R]

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_comm (neg a) a, add_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg]
  symm
  calc
    add (add a b) (add (neg a) (neg b))
        = add a (add b (add (neg a) (neg b))) := add_assoc a b _
    _   = add a (add (add b (neg a)) (neg b)) := by rw [← add_assoc b (neg a) (neg b)]
    _   = add a (add (add (neg a) b) (neg b)) := by rw [add_comm b (neg a)]
    _   = add a (add (neg a) (add b (neg b))) := by rw [add_assoc (neg a) b (neg b)]
    _   = add a (add (neg a) zero) := by rw [add_neg]
    _   = add a (neg a) := by rw [add_zero]
    _   = zero := add_neg a

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← left_distrib, add_neg, mul_zero, add_neg]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem add_4_interchange (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  calc
    add (add a b) (add c d)
        = add a (add b (add c d)) := add_assoc a b _
    _   = add a (add (add b c) d) := by rw [← add_assoc b c d]
    _   = add a (add (add c b) d) := by rw [add_comm b c]
    _   = add a (add c (add b d)) := by rw [add_assoc c b d]
    _   = add (add a c) (add b d) := by rw [← add_assoc a c _]

end CommRing

/-- Recursive algebraic integer ring Z[sqrt(r_0), ..., sqrt(r_{k-1})]. -/
inductive MQInt : List Int → Type
  | base (n : Int) : MQInt []
  | ext (r : Int) {rs : List Int} (a b : MQInt rs) : MQInt (r :: rs)
  deriving Repr, BEq, DecidableEq

namespace MQInt

def zero : {rs : List Int} → MQInt rs
  | [] => .base 0
  | r :: _ => .ext r zero zero

def ofInt : {rs : List Int} → Int → MQInt rs
  | [], n => .base n
  | r :: _, n => .ext r (ofInt n) zero

def add : {rs : List Int} → MQInt rs → MQInt rs → MQInt rs
  | [], .base m, .base n => .base (m + n)
  | _ :: _, .ext r a1 b1, .ext _ a2 b2 => .ext r (add a1 a2) (add b1 b2)

def neg : {rs : List Int} → MQInt rs → MQInt rs
  | [], .base m => .base (-m)
  | _ :: _, .ext r a b => .ext r (neg a) (neg b)

def sub {rs : List Int} (x y : MQInt rs) : MQInt rs :=
  add x (neg y)

def scale (c : Int) : {rs : List Int} → MQInt rs → MQInt rs
  | [], .base m => .base (c * m)
  | _ :: _, .ext r a b => .ext r (scale c a) (scale c b)

def mul : {rs : List Int} → MQInt rs → MQInt rs → MQInt rs
  | [], .base m, .base n => .base (m * n)
  | _ :: _, .ext r a1 b1, .ext _ a2 b2 =>
      .ext r (add (mul a1 a2) (scale r (mul b1 b2))) (add (mul a1 b2) (mul b1 a2))

def sq {rs : List Int} (x : MQInt rs) : MQInt rs := mul x x

/-- Assignment of square roots in a target CommRing R matching the radical list. -/
inductive Roots (R : Type u) [CommRing R] : List Int → Type u
  | nil : Roots R []
  | cons {r : Int} {rs : List Int} (rt : R) (sq : CommRing.mul rt rt = CommRing.ofInt r)
      (rest : Roots R rs) : Roots R (r :: rs)

def eval {R : Type u} [CommRing R] : {rs : List Int} → Roots R rs → MQInt rs → R
  | [], _, .base n => CommRing.ofInt n
  | _ :: _, .cons rt _ rest, .ext _ a b =>
      CommRing.add (a.eval rest) (CommRing.mul (b.eval rest) rt)

theorem eval_zero {R : Type u} [CommRing R] :
    ∀ {rs : List Int} (roots : Roots R rs), (zero : MQInt rs).eval roots = CommRing.zero
  | [], .nil => CommRing.ofInt_zero
  | _ :: _, .cons rt _ rest => by
      simp [zero, eval, eval_zero rest, CommRing.zero_mul, CommRing.zero_add]

theorem eval_ofInt {R : Type u} [CommRing R] (n : Int) :
    ∀ {rs : List Int} (roots : Roots R rs), (ofInt n : MQInt rs).eval roots = CommRing.ofInt n
  | [], .nil => rfl
  | _ :: _, .cons rt _ rest => by
      simp [ofInt, eval, eval_ofInt n rest, eval_zero rest, CommRing.zero_mul, CommRing.add_zero]

theorem eval_add {R : Type u} [CommRing R] :
    ∀ {rs : List Int} (roots : Roots R rs) (x y : MQInt rs),
      (add x y).eval roots = CommRing.add (x.eval roots) (y.eval roots)
  | [], .nil, .base m, .base n => CommRing.ofInt_add m n
  | _ :: _, .cons rt _ rest, .ext _ a1 b1, .ext _ a2 b2 => by
      simp only [add, eval]
      rw [eval_add rest a1 a2, eval_add rest b1 b2, CommRing.right_distrib]
      exact CommRing.add_4_interchange _ _ _ _

theorem eval_neg {R : Type u} [CommRing R] :
    ∀ {rs : List Int} (roots : Roots R rs) (x : MQInt rs),
      (neg x).eval roots = CommRing.neg (x.eval roots)
  | [], .nil, .base m => CommRing.ofInt_neg m
  | _ :: _, .cons rt _ rest, .ext _ a b => by
      simp only [neg, eval]
      rw [eval_neg rest a, eval_neg rest b, CommRing.neg_mul, CommRing.neg_add]

theorem eval_sub {R : Type u} [CommRing R] {rs : List Int} (roots : Roots R rs) (x y : MQInt rs) :
    (sub x y).eval roots = CommRing.sub (x.eval roots) (y.eval roots) := by
  rw [sub, eval_add, eval_neg, CommRing.sub_eq_add_neg]

theorem eval_scale {R : Type u} [CommRing R] (c : Int) :
    ∀ {rs : List Int} (roots : Roots R rs) (x : MQInt rs),
      (scale c x).eval roots = CommRing.mul (CommRing.ofInt c) (x.eval roots)
  | [], .nil, .base m => CommRing.ofInt_mul c m
  | _ :: _, .cons rt _ rest, .ext _ a b => by
      simp only [scale, eval]
      rw [eval_scale c rest a, eval_scale c rest b, CommRing.left_distrib, CommRing.mul_assoc]

theorem eval_mul {R : Type u} [CommRing R] :
    ∀ {rs : List Int} (roots : Roots R rs) (x y : MQInt rs),
      (mul x y).eval roots = CommRing.mul (x.eval roots) (y.eval roots)
  | [], .nil, .base m, .base n => CommRing.ofInt_mul m n
  | r :: rs, .cons rt hsq rest, .ext _ a1 b1, .ext _ a2 b2 => by
      simp only [mul, eval]
      rw [eval_add, eval_mul rest a1 a2, eval_scale r, eval_mul rest b1 b2]
      rw [eval_add, eval_mul rest a1 b2, eval_mul rest b1 a2]
      let ea1 := a1.eval rest
      let eb1 := b1.eval rest
      let ea2 := a2.eval rest
      let eb2 := b2.eval rest
      change CommRing.add (CommRing.add (CommRing.mul ea1 ea2)
                            (CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2)))
                          (CommRing.mul (CommRing.add (CommRing.mul ea1 eb2) (CommRing.mul eb1 ea2)) rt)
           = CommRing.mul (CommRing.add ea1 (CommRing.mul eb1 rt))
                          (CommRing.add ea2 (CommRing.mul eb2 rt))
      have h_last : CommRing.mul (CommRing.mul eb1 rt) (CommRing.mul eb2 rt) =
          CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2) := by
        calc
          CommRing.mul (CommRing.mul eb1 rt) (CommRing.mul eb2 rt)
              = CommRing.mul eb1 (CommRing.mul rt (CommRing.mul eb2 rt)) := CommRing.mul_assoc _ _ _
          _   = CommRing.mul eb1 (CommRing.mul (CommRing.mul eb2 rt) rt) := by rw [CommRing.mul_comm rt _]
          _   = CommRing.mul eb1 (CommRing.mul eb2 (CommRing.mul rt rt)) := by rw [CommRing.mul_assoc eb2 rt rt]
          _   = CommRing.mul eb1 (CommRing.mul eb2 (CommRing.ofInt r)) := by rw [hsq]
          _   = CommRing.mul (CommRing.mul eb1 eb2) (CommRing.ofInt r) := by rw [← CommRing.mul_assoc]
          _   = CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2) := CommRing.mul_comm _ _
      have h_m1 : CommRing.mul (CommRing.mul eb1 rt) ea2 = CommRing.mul (CommRing.mul eb1 ea2) rt := by
        rw [CommRing.mul_assoc, CommRing.mul_comm rt ea2, ← CommRing.mul_assoc]
      have h_m2 : CommRing.mul ea1 (CommRing.mul eb2 rt) = CommRing.mul (CommRing.mul ea1 eb2) rt := by
        rw [← CommRing.mul_assoc]
      symm
      calc
        CommRing.mul (CommRing.add ea1 (CommRing.mul eb1 rt)) (CommRing.add ea2 (CommRing.mul eb2 rt))
            = CommRing.add (CommRing.mul (CommRing.add ea1 (CommRing.mul eb1 rt)) ea2)
                           (CommRing.mul (CommRing.add ea1 (CommRing.mul eb1 rt)) (CommRing.mul eb2 rt)) :=
                CommRing.left_distrib _ _ _
        _   = CommRing.add (CommRing.add (CommRing.mul ea1 ea2) (CommRing.mul (CommRing.mul eb1 rt) ea2))
                           (CommRing.add (CommRing.mul ea1 (CommRing.mul eb2 rt))
                                         (CommRing.mul (CommRing.mul eb1 rt) (CommRing.mul eb2 rt))) := by
                rw [CommRing.right_distrib ea1 (CommRing.mul eb1 rt) ea2,
                    CommRing.right_distrib ea1 (CommRing.mul eb1 rt) (CommRing.mul eb2 rt)]
        _   = CommRing.add (CommRing.add (CommRing.mul ea1 ea2) (CommRing.mul (CommRing.mul eb1 ea2) rt))
                           (CommRing.add (CommRing.mul (CommRing.mul ea1 eb2) rt)
                                         (CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2))) := by
                rw [h_m1, h_m2, h_last]
        _   = CommRing.add (CommRing.add (CommRing.mul ea1 ea2) (CommRing.mul (CommRing.mul eb1 ea2) rt))
                           (CommRing.add (CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2))
                                         (CommRing.mul (CommRing.mul ea1 eb2) rt)) := by
                rw [CommRing.add_comm (CommRing.mul (CommRing.mul ea1 eb2) rt)]
        _   = CommRing.add (CommRing.add (CommRing.mul ea1 ea2)
                                         (CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2)))
                           (CommRing.add (CommRing.mul (CommRing.mul eb1 ea2) rt)
                                         (CommRing.mul (CommRing.mul ea1 eb2) rt)) :=
                CommRing.add_4_interchange _ _ _ _
        _   = CommRing.add (CommRing.add (CommRing.mul ea1 ea2)
                                         (CommRing.mul (CommRing.ofInt r) (CommRing.mul eb1 eb2)))
                           (CommRing.mul (CommRing.add (CommRing.mul ea1 eb2) (CommRing.mul eb1 ea2)) rt) := by
                rw [CommRing.add_comm (CommRing.mul (CommRing.mul eb1 ea2) rt),
                    ← CommRing.right_distrib]

theorem eval_sq {R : Type u} [CommRing R] {rs : List Int} (roots : Roots R rs) (x : MQInt rs) :
    (sq x).eval roots = CommRing.mul (x.eval roots) (x.eval roots) :=
  eval_mul roots x x

/-- Helper to construct depth-2 element in Q(sqrt(r1), sqrt(r2)) from 4 coeffs (1, r1, r2, r1*r2). -/
def ofCoeffs2 (r1 r2 : Int) (c0 c1 c2 c3 : Int) : MQInt [r1, r2] :=
  .ext r1 (.ext r2 (.base c0) (.base c2)) (.ext r2 (.base c1) (.base c3))

/-- Helper to construct depth-4 element in Q(sqrt(r1), sqrt(r2), sqrt(r3), sqrt(r4)) from 16 coeffs.
    Bitmask convention: bit 0 -> r1, bit 1 -> r2, bit 2 -> r3, bit 3 -> r4. -/
def ofCoeffs4 (r1 r2 r3 r4 : Int)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Int) :
    MQInt [r1, r2, r3, r4] :=
  .ext r1
    (.ext r2
      (.ext r3 (.ext r4 (.base c0) (.base c8)) (.ext r4 (.base c4) (.base c12)))
      (.ext r3 (.ext r4 (.base c2) (.base c10)) (.ext r4 (.base c6) (.base c14))))
    (.ext r2
      (.ext r3 (.ext r4 (.base c1) (.base c9)) (.ext r4 (.base c5) (.base c13)))
      (.ext r3 (.ext r4 (.base c3) (.base c11)) (.ext r4 (.base c7) (.base c15))))

end MQInt

/-- Exact fraction num / den in Q(sqrt(r_0), ...). -/
structure MQElem (rs : List Int) where
  num : MQInt rs
  den : Nat
  deriving Repr, BEq, DecidableEq

structure MQPoint (rs : List Int) where
  x : MQElem rs
  y : MQElem rs
  deriving Repr, BEq, DecidableEq

/-- Exact check that ||p - q||^2 == 1 with nonzero denominators (no division or float). -/
def distSqEqOne {rs : List Int} (p q : MQPoint rs) : Bool :=
  if p.x.den == 0 || q.x.den == 0 || p.y.den == 0 || q.y.den == 0 then
    false
  else
    let dxNum := MQInt.sub (MQInt.scale (Int.ofNat q.x.den) p.x.num)
                           (MQInt.scale (Int.ofNat p.x.den) q.x.num)
    let dyNum := MQInt.sub (MQInt.scale (Int.ofNat q.y.den) p.y.num)
                           (MQInt.scale (Int.ofNat p.y.den) q.y.num)
    let dxDen : Int := Int.ofNat (p.x.den * q.x.den)
    let dyDen : Int := Int.ofNat (p.y.den * q.y.den)
    let lhs := MQInt.add (MQInt.scale (dyDen * dyDen) (MQInt.sq dxNum))
                         (MQInt.scale (dxDen * dxDen) (MQInt.sq dyNum))
    let rhs := MQInt.ofInt ((dxDen * dyDen) * (dxDen * dyDen))
    decide (lhs = rhs)

def allUnitEdges {rs : List Int} (pts : Array (MQPoint rs)) (edges : List (Nat × Nat)) : Bool :=
  edges.all fun (u, v) =>
    if hu : u < pts.size then
      if hv : v < pts.size then
        u != v && distSqEqOne pts[u] pts[v]
      else false
    else false

/-- Ring-homomorphism soundness of distSqEqOne in any CommRing R.
    If x_p, y_p, x_q, y_q in R satisfy `den * coord = eval num`, then `distSqEqOne p q = true`
    guarantees `D^2 * ((x_p - x_q)^2 + (y_p - y_q)^2) = D^2` where `D = px.den * qx.den * py.den * qy.den`. -/
theorem distSqEqOne_sound {R : Type u} [CommRing R] {rs : List Int} (roots : MQInt.Roots R rs)
    (p q : MQPoint rs) (xp yp xq yq : R)
    (hpx : CommRing.mul (CommRing.ofInt (Int.ofNat p.x.den)) xp = p.x.num.eval roots)
    (hpy : CommRing.mul (CommRing.ofInt (Int.ofNat p.y.den)) yp = p.y.num.eval roots)
    (hqx : CommRing.mul (CommRing.ofInt (Int.ofNat q.x.den)) xq = q.x.num.eval roots)
    (hqy : CommRing.mul (CommRing.ofInt (Int.ofNat q.y.den)) yq = q.y.num.eval roots)
    (hchk : distSqEqOne p q = true) :
    let dxDen := CommRing.ofInt (Int.ofNat (p.x.den * q.x.den))
    let dyDen := CommRing.ofInt (Int.ofNat (p.y.den * q.y.den))
    let D := CommRing.mul dxDen dyDen
    let d2 := CommRing.mul D D
    let distSq := CommRing.add (CommRing.mul (CommRing.sub xp xq) (CommRing.sub xp xq))
                               (CommRing.mul (CommRing.sub yp yq) (CommRing.sub yp yq))
    CommRing.mul d2 distSq = d2 := by
  unfold distSqEqOne at hchk
  split at hchk
  · contradiction
  · simp only [decide_eq_true_eq] at hchk
    have hev := congrArg (MQInt.eval roots) hchk
    rw [MQInt.eval_add, MQInt.eval_scale, MQInt.eval_scale, MQInt.eval_sq, MQInt.eval_sq,
        MQInt.eval_sub, MQInt.eval_sub, MQInt.eval_scale, MQInt.eval_scale,
        MQInt.eval_scale, MQInt.eval_scale, MQInt.eval_ofInt] at hev
    rw [← hpx, ← hqx, ← hpy, ← hqy] at hev
    -- Let ring helper rewrite dxNum.eval and dyNum.eval:
    have h_dx :
        CommRing.sub (CommRing.mul (CommRing.ofInt (Int.ofNat q.x.den))
                        (CommRing.mul (CommRing.ofInt (Int.ofNat p.x.den)) xp))
                     (CommRing.mul (CommRing.ofInt (Int.ofNat p.x.den))
                        (CommRing.mul (CommRing.ofInt (Int.ofNat q.x.den)) xq)) =
        CommRing.mul (CommRing.ofInt (Int.ofNat (p.x.den * q.x.den))) (CommRing.sub xp xq) := by
      rw [← CommRing.mul_assoc, ← CommRing.mul_assoc]
      rw [CommRing.mul_comm (CommRing.ofInt (Int.ofNat q.x.den)) (CommRing.ofInt (Int.ofNat p.x.den))]
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
      rw [CommRing.left_distrib, CommRing.mul_neg]
      have hxmul :
          CommRing.mul (R := R) (CommRing.ofInt (R := R) (Int.ofNat p.x.den))
                                (CommRing.ofInt (R := R) (Int.ofNat q.x.den)) =
          CommRing.ofInt (R := R) (Int.ofNat (p.x.den * q.x.den)) := by
        rw [← CommRing.ofInt_mul (R := R)]
        rfl
      rw [hxmul]
    have h_dy :
        CommRing.sub (CommRing.mul (CommRing.ofInt (Int.ofNat q.y.den))
                        (CommRing.mul (CommRing.ofInt (Int.ofNat p.y.den)) yp))
                     (CommRing.mul (CommRing.ofInt (Int.ofNat p.y.den))
                        (CommRing.mul (CommRing.ofInt (Int.ofNat q.y.den)) yq)) =
        CommRing.mul (CommRing.ofInt (Int.ofNat (p.y.den * q.y.den))) (CommRing.sub yp yq) := by
      rw [← CommRing.mul_assoc, ← CommRing.mul_assoc]
      rw [CommRing.mul_comm (CommRing.ofInt (Int.ofNat q.y.den)) (CommRing.ofInt (Int.ofNat p.y.den))]
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
      rw [CommRing.left_distrib, CommRing.mul_neg]
      have hymul :
          CommRing.mul (R := R) (CommRing.ofInt (R := R) (Int.ofNat p.y.den))
                                (CommRing.ofInt (R := R) (Int.ofNat q.y.den)) =
          CommRing.ofInt (R := R) (Int.ofNat (p.y.den * q.y.den)) := by
        rw [← CommRing.ofInt_mul (R := R)]
        rfl
      rw [hymul]
    rw [h_dx, h_dy] at hev
    -- Factor out D^2 = (dxDen*dyDen)^2
    let dxD : R := CommRing.ofInt (R := R) (Int.ofNat (p.x.den * q.x.den))
    let dyD : R := CommRing.ofInt (R := R) (Int.ofNat (p.y.den * q.y.den))
    let dx : R := CommRing.sub xp xq
    let dy : R := CommRing.sub yp yq
    change CommRing.add (CommRing.mul (CommRing.ofInt (Int.ofNat (p.y.den * q.y.den) * Int.ofNat (p.y.den * q.y.den)))
                                      (CommRing.mul (CommRing.mul dxD dx) (CommRing.mul dxD dx)))
                        (CommRing.mul (CommRing.ofInt (Int.ofNat (p.x.den * q.x.den) * Int.ofNat (p.x.den * q.x.den)))
                                      (CommRing.mul (CommRing.mul dyD dy) (CommRing.mul dyD dy)))
         = CommRing.ofInt ((Int.ofNat (p.x.den * q.x.den) * Int.ofNat (p.y.den * q.y.den)) *
                           (Int.ofNat (p.x.den * q.x.den) * Int.ofNat (p.y.den * q.y.den))) at hev
    have h_cast_x : CommRing.ofInt (R := R) (Int.ofNat (p.x.den * q.x.den) * Int.ofNat (p.x.den * q.x.den)) =
        CommRing.mul dxD dxD := by
      rw [CommRing.ofInt_mul (R := R)]
    have h_cast_y : CommRing.ofInt (R := R) (Int.ofNat (p.y.den * q.y.den) * Int.ofNat (p.y.den * q.y.den)) =
        CommRing.mul dyD dyD := by
      rw [CommRing.ofInt_mul (R := R)]
    have h_cast_xy :
        CommRing.ofInt (R := R) ((Int.ofNat (p.x.den * q.x.den) * Int.ofNat (p.y.den * q.y.den)) *
                        (Int.ofNat (p.x.den * q.x.den) * Int.ofNat (p.y.den * q.y.den))) =
        CommRing.mul (CommRing.mul dxD dyD) (CommRing.mul dxD dyD) := by
      rw [CommRing.ofInt_mul (R := R), CommRing.ofInt_mul (R := R)]
    rw [h_cast_x, h_cast_y, h_cast_xy] at hev
    have rearrange : ∀ (a b : R),
        CommRing.mul (CommRing.mul a b) (CommRing.mul a b) =
        CommRing.mul (CommRing.mul a a) (CommRing.mul b b) := by
      intro a b
      calc
        CommRing.mul (CommRing.mul a b) (CommRing.mul a b)
            = CommRing.mul a (CommRing.mul b (CommRing.mul a b)) := CommRing.mul_assoc _ _ _
        _   = CommRing.mul a (CommRing.mul (CommRing.mul b a) b) := by rw [← CommRing.mul_assoc b a b]
        _   = CommRing.mul a (CommRing.mul (CommRing.mul a b) b) := by rw [CommRing.mul_comm b a]
        _   = CommRing.mul a (CommRing.mul a (CommRing.mul b b)) := by rw [CommRing.mul_assoc a b b]
        _   = CommRing.mul (CommRing.mul a a) (CommRing.mul b b) := by rw [← CommRing.mul_assoc]
    have t1 :
        CommRing.mul (CommRing.mul dyD dyD)
                     (CommRing.mul (CommRing.mul dxD dx) (CommRing.mul dxD dx)) =
        CommRing.mul (CommRing.mul (CommRing.mul dxD dyD) (CommRing.mul dxD dyD))
                     (CommRing.mul dx dx) := by
      rw [rearrange dxD dx, rearrange dxD dyD]
      rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.mul dyD dyD) (CommRing.mul dxD dxD)]
    have t2 :
        CommRing.mul (CommRing.mul dxD dxD)
                     (CommRing.mul (CommRing.mul dyD dy) (CommRing.mul dyD dy)) =
        CommRing.mul (CommRing.mul (CommRing.mul dxD dyD) (CommRing.mul dxD dyD))
                     (CommRing.mul dy dy) := by
      rw [rearrange dyD dy, rearrange dxD dyD, ← CommRing.mul_assoc]
    rw [t1, t2, ← CommRing.left_distrib] at hev
    exact hev

end HadwigerNelson.Algebra
