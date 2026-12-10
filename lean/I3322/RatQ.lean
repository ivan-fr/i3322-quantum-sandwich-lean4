import I3322.Algebra

/-!
  Minimal Zero-Mathlib Exact Rational Number Field (`RatQ`) Implementing
  `OrderedCommRing RatQ` for Exact Finite-Dimensional Quantum Strategies.

  Zero external dependencies, zero sorry, zero native_decide.
-/

namespace I3322

/-- Raw unreduced rational fraction with strictly positive integer denominator. -/
structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

/-- Equivalence relation on raw fractions: cross-multiplication equality. -/
def RawRat.equiv (a b : RawRat) : Prop :=
  a.num * b.den = b.num * a.den

theorem RawRat.equiv_refl (a : RawRat) : a.equiv a := rfl

theorem RawRat.equiv_symm {a b : RawRat} (h : a.equiv b) : b.equiv a := h.symm

theorem RawRat.equiv_trans {a b c : RawRat} (hab : a.equiv b) (hbc : b.equiv c) : a.equiv c := by
  unfold RawRat.equiv at *
  have h1 : a.num * c.den * b.den = b.num * c.den * a.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = b.num * a.den * c.den := by rw [hab]
    _ = b.num * c.den * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have h2 : b.num * c.den * a.den = c.num * a.den * b.den := by
    calc b.num * c.den * a.den = c.num * b.den * a.den := by rw [hbc]
    _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have h3 : (a.num * c.den - c.num * a.den) * b.den = 0 := by
    rw [Int.sub_mul, h1, h2, Int.sub_self]
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  rcases Int.mul_eq_zero.mp h3 with hsub | hb0
  · exact Int.sub_eq_zero.mp hsub
  · exact absurd hb0 hbne

instance rawRatSetoid : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨RawRat.equiv_refl, RawRat.equiv_symm, RawRat.equiv_trans⟩

/-- Exact rational numbers defined as the quotient of `RawRat` by cross-multiplication. -/
def RatQ : Type := Quotient rawRatSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ :=
  Quotient.mk rawRatSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by omega)

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

private theorem mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (mul_pos_int a.den_pos b.den_pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      rw [Int.add_mul, Int.add_mul]
      have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
        calc a₁.num * b₁.den * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm b₁.den (a₂.den * b₂.den), ← Int.mul_assoc,
                    ← Int.mul_assoc, Int.mul_assoc (a₁.num * a₂.den), Int.mul_comm b₂.den b₁.den]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
                simp only [Int.mul_comm, Int.mul_left_comm]
      have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₁.den (a₂.den * b₂.den), ← Int.mul_assoc,
                    Int.mul_comm a₂.den b₂.den, ← Int.mul_assoc, Int.mul_assoc (b₁.num * b₂.den),
                    Int.mul_comm a₂.den a₁.den]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_assoc, Int.mul_comm b₁.den (a₁.den * a₂.den), ← Int.mul_assoc,
                    Int.mul_comm a₁.den a₂.den, ← Int.mul_assoc, Int.mul_assoc (b₂.num * a₂.den)]
      rw [h1, h2])

def neg : RatQ → RatQ :=
  Quotient.lift
    (fun a => mk (-a.num) a.den a.den_pos)
    (fun a₁ a₂ ha => by
      apply Quotient.sound
      change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      rw [Int.neg_mul, Int.neg_mul, ha])

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (mul_pos_int a.den_pos b.den_pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change a₁.num * b₁.num * (a₂.den * b₂.den) = a₂.num * b₂.num * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      calc a₁.num * b₁.num * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b₁.num a₂.den b₂.den, Int.mul_comm b₁.num a₂.den,
                  Int.mul_assoc a₂.den b₁.num b₂.den, ← Int.mul_assoc]
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
      _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc a₁.den b₂.num b₁.den, Int.mul_comm a₁.den b₂.num,
                  Int.mul_assoc b₂.num a₁.den b₁.den, ← Int.mul_assoc])

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂
    (fun a b => a.num * b.den ≤ b.num * a.den)
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply propext
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      have hpos1 : 0 < a₂.den * b₂.den := mul_pos_int a₂.den_pos b₂.den_pos
      have hpos2 : 0 < a₁.den * b₁.den := mul_pos_int a₁.den_pos b₁.den_pos
      have hlhs : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
        calc a₁.num * b₁.den * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm b₁.den (a₂.den * b₂.den), ← Int.mul_assoc,
                    ← Int.mul_assoc, Int.mul_assoc (a₁.num * a₂.den), Int.mul_comm b₂.den b₁.den]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
                simp only [Int.mul_comm, Int.mul_left_comm]
      have hrhs : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₁.den (a₂.den * b₂.den), ← Int.mul_assoc,
                    Int.mul_comm a₂.den b₂.den, ← Int.mul_assoc, Int.mul_assoc (b₁.num * b₂.den),
                    Int.mul_comm a₂.den a₁.den]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_assoc, Int.mul_comm b₁.den (a₁.den * a₂.den), ← Int.mul_assoc,
                    Int.mul_comm a₁.den a₂.den, ← Int.mul_assoc, Int.mul_assoc (b₂.num * a₂.den)]
      constructor
      · intro h
        have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
        rw [hlhs, hrhs] at hm
        exact Int.le_of_mul_le_mul_right hm hpos2
      · intro h
        have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
        rw [← hlhs, ← hrhs] at hm
        exact Int.le_of_mul_le_mul_right hm hpos1)

theorem mk_eq_mk {n₁ d₁ n₂ d₂ : Int} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h : n₁ * d₂ = n₂ * d₁) : mk n₁ d₁ hd₁ = mk n₂ d₂ hd₂ :=
  Quotient.sound h

theorem mk_le_mk {n₁ d₁ n₂ d₂ : Int} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h : n₁ * d₂ ≤ n₂ * d₁) : le (mk n₁ d₁ hd₁) (mk n₂ d₂ hd₂) := h

theorem le_mk_iff {n₁ d₁ n₂ d₂ : Int} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    le (mk n₁ d₁ hd₁) (mk n₂ d₂ hd₂) ↔ n₁ * d₂ ≤ n₂ * d₁ := Iff.rfl

theorem add_comm (x y : RatQ) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem add_assoc (x y z : RatQ) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_assoc a.den b.den c.den]
  have h1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Int.mul_assoc _ _ _
  have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have h3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [h1, h2, h3, Int.add_assoc]

theorem zero_add (x : RatQ) : add zero x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  simp

theorem add_left_neg (x : RatQ) : add (neg x) x = zero := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]

theorem mul_comm (x y : RatQ) : mul x y = mul y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change a.num * b.num * (b.den * a.den) = b.num * a.num * (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem mul_assoc (x y z : RatQ) : mul (mul x y) z = mul x (mul y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change a.num * b.num * c.num * (a.den * (b.den * c.den)) =
         a.num * (b.num * c.num) * (a.den * b.den * c.den)
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem one_mul (x : RatQ) : mul one x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change 1 * a.num * a.den = a.num * (1 * a.den)
  simp

theorem left_distrib (x y z : RatQ) : mul x (add y z) = add (mul x y) (mul x z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change a.num * (b.num * c.den + c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
         (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · simp only [Int.mul_comm, Int.mul_left_comm]
  · simp only [Int.mul_comm, Int.mul_left_comm]

theorem le_refl (x : RatQ) : le x x := by
  refine Quotient.inductionOn x (fun a => Int.le_refl _)

theorem le_trans {x y z : RatQ} (hxy : le x y) (hyz : le y z) : le x z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) hxy hyz
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den ≤ c.num * b.den at h2
  change a.num * c.den ≤ c.num * a.den
  have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
  have hm2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  rw [hmid] at hm1
  have hchain := Int.le_trans hm1 hm2
  have hl : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have hr : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  rw [hl, hr] at hchain
  exact Int.le_of_mul_le_mul_right hchain b.den_pos

theorem add_le_add_left {x y : RatQ} (h : le x y) (z : RatQ) : le (add z x) (add z y) := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 => ?_) h
  change a.num * b.den ≤ b.num * a.den at h1
  change (c.num * a.den + a.num * c.den) * (c.den * b.den) ≤
         (c.num * b.den + b.num * c.den) * (c.den * a.den)
  rw [Int.add_mul, Int.add_mul]
  have heq : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
    calc c.num * a.den * (c.den * b.den)
        = c.num * (a.den * (c.den * b.den)) := Int.mul_assoc _ _ _
    _ = c.num * (b.den * (c.den * a.den)) := by
          congr 1
          rw [← Int.mul_assoc, Int.mul_comm a.den c.den, Int.mul_assoc, Int.mul_comm a.den b.den,
              ← Int.mul_assoc, Int.mul_comm c.den b.den, Int.mul_assoc]
    _ = c.num * b.den * (c.den * a.den) := (Int.mul_assoc _ _ _).symm
  rw [heq]
  have hpos : 0 ≤ c.den * c.den := Int.le_of_lt (mul_pos_int c.den_pos c.den_pos)
  have hm := Int.mul_le_mul_of_nonneg_right h1 hpos
  have hl : a.num * b.den * (c.den * c.den) = a.num * c.den * (c.den * b.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have hr : b.num * a.den * (c.den * c.den) = b.num * c.den * (c.den * a.den) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [hl, hr] at hm
  exact Int.add_le_add_left hm _

theorem mul_nonneg {x y : RatQ} (hx : le zero x) (hy : le zero y) : le zero (mul x y) := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  change 0 * a.den ≤ a.num * 1 at ha
  change 0 * b.den ≤ b.num * 1 at hb
  change 0 * (a.den * b.den) ≤ a.num * b.num * 1
  simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem zero_le_one : le zero one := by
  change (0 : Int) * 1 ≤ 1 * 1
  omega

/-- Exact `OrderedCommRing` instance for `RatQ`. -/
def ratRing : OrderedCommRing RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  le := le
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := fun a => by rw [add_comm, add_left_neg]
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := left_distrib
  le_refl := le_refl
  le_trans := fun _ _ _ h1 h2 => le_trans h1 h2
  add_le_add_left := fun _ _ c h => add_le_add_left h c
  mul_nonneg := fun _ _ ha hb => mul_nonneg ha hb
  zero_le_one := zero_le_one

/-- Exact reciprocal of a strictly positive integer as a `RatQ`. -/
def invPos (d : Int) (hd : 0 < d) : RatQ := mk 1 d hd

theorem ofInt_eq (n : Int) : ratRing.ofInt n = ofInt n := by
  have hnat : ∀ k : Nat, OrderedCommRing.ofNat ratRing k = ofInt (Int.ofNat k) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        simp only [OrderedCommRing.ofNat, ih]
        apply Quotient.sound
        change ((Int.ofNat m) * 1 + 1 * 1) * 1 = Int.ofNat (m + 1) * (1 * 1)
        simp only [Int.mul_one, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
      change neg (OrderedCommRing.ofNat ratRing (k + 1)) = ofInt (Int.negSucc k)
      rw [hnat (k + 1)]
      apply Quotient.sound
      change (-(Int.ofNat (k + 1))) * 1 = Int.negSucc k * 1
      simp only [Int.mul_one]
      rfl

theorem mk_eq_mul_invPos (n d : Int) (hd : 0 < d) :
    mk n d hd = mul (ofInt n) (invPos d hd) := by
  apply Quotient.sound
  change n * (1 * d) = (n * 1) * d
  simp

theorem mul_invPos_cancel (d : Int) (hd : 0 < d) :
    mul (ofInt d) (invPos d hd) = one := by
  apply Quotient.sound
  change (d * 1) * 1 = 1 * (1 * d)
  simp

theorem sq_nonneg (x : RatQ) : le zero (mul x x) := by
  refine Quotient.inductionOn x (fun a => ?_)
  change 0 * (a.den * a.den) ≤ a.num * a.num * 1
  rw [Int.zero_mul, Int.mul_one]
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a.num := by omega
    have hsq : (-a.num) * (-a.num) = a.num * a.num := by rw [Int.neg_mul_neg]
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

theorem invPos_nonneg (d : Int) (hd : 0 < d) : le zero (invPos d hd) := by
  change (0 : Int) * d ≤ 1 * 1
  omega

theorem ofInt_nonneg_iff (n : Int) : le zero (ofInt n) ↔ 0 ≤ n := by
  change (0 : Int) * 1 ≤ n * 1 ↔ 0 ≤ n
  simp

theorem ofInt_mul_eq (a b : Int) : mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  apply Quotient.sound
  change (a * b) * 1 = (a * b) * (1 * 1)
  simp

theorem ofInt_add_eq (a b : Int) : add (ofInt a) (ofInt b) = ofInt (a + b) := by
  apply Quotient.sound
  change (a * 1 + b * 1) * 1 = (a + b) * (1 * 1)
  simp

theorem ofInt_neg_eq (a : Int) : neg (ofInt a) = ofInt (-a) := by
  apply Quotient.sound
  change (-a) * 1 = (-a) * 1
  rfl

theorem mk_add_mk_same_den (a b d : Int) (hd : 0 < d) :
    add (mk a d hd) (mk b d hd) = mk (a + b) d hd := by
  apply Quotient.sound
  change (a * d + b * d) * d = (a + b) * (d * d)
  rw [← Int.add_mul, Int.mul_assoc]

theorem mk_mul_mk (a b c d : Int) (hb : 0 < b) (hd : 0 < d) :
    mul (mk a b hb) (mk c d hd) = mk (a * c) (b * d) (mul_pos_int hb hd) := rfl

theorem mk_neg (a d : Int) (hd : 0 < d) :
    neg (mk a d hd) = mk (-a) d hd := rfl

theorem add_zero (x : RatQ) : add x zero = x := ratRing.add_zero x
theorem add_neg (x : RatQ) : add x (neg x) = zero := ratRing.add_neg x
theorem add_left_comm (x y z : RatQ) : add x (add y z) = add y (add x z) := by
  rw [← add_assoc, add_comm x y, add_assoc]
theorem mul_one (x : RatQ) : mul x one = x := ratRing.mul_one x
theorem mul_zero (x : RatQ) : mul x zero = zero := ratRing.mul_zero x
theorem zero_mul (x : RatQ) : mul zero x = zero := ratRing.zero_mul x
theorem mul_left_comm (x y z : RatQ) : mul x (mul y z) = mul y (mul x z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]
theorem right_distrib (x y z : RatQ) : mul (add x y) z = add (mul x z) (mul y z) := ratRing.right_distrib x y z
theorem mul_neg (x y : RatQ) : mul x (neg y) = neg (mul x y) := ratRing.mul_neg x y
theorem neg_mul (x y : RatQ) : mul (neg x) y = neg (mul x y) := ratRing.neg_mul x y
theorem neg_neg (x : RatQ) : neg (neg x) = x := ratRing.neg_neg x
theorem neg_zero : neg zero = zero := ratRing.neg_zero
theorem neg_add_distrib (x y : RatQ) : neg (add x y) = add (neg x) (neg y) := ratRing.neg_add_distrib x y
theorem neg_mul_neg (x y : RatQ) : mul (neg x) (neg y) = mul x y := ratRing.neg_mul_neg x y
theorem le_of_sub_nonneg {x y : RatQ} (h : le zero (add y (neg x))) : le x y := ratRing.le_of_sub_nonneg h
theorem mul_le_mul_of_nonneg_left {c x y : RatQ} (hc : le zero c) (hxy : le x y) :
    le (mul c x) (mul c y) := by
  have hsub := add_le_add_left hxy (neg x)
  rw [add_left_neg] at hsub
  have hm := mul_nonneg hc hsub
  rw [left_distrib, mul_neg, add_comm] at hm
  exact le_of_sub_nonneg hm

end RatQ

end I3322
