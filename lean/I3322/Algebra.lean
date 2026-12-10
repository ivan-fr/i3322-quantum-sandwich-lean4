/-!
  Core Non-Commutative *-Algebra, Commuting-Operator Quantum State Model,
  and Exact NC-SOS Soundness Bridge for the Bipartite (3,3,2,2) Bell Scenario (I_3322).

  Zero external dependencies (no Mathlib, no sorry, no native_decide).
  Every algebraic identity is proved directly inside the Lean 4.36.0 kernel.
-/

namespace I3322

/-- Generators of the bipartite (3,3,2,2) dichotomic commuting-operator algebra:
    Alice's involutions A_0, A_1, A_2 and Bob's involutions B_0, B_1, B_2. -/
inductive Gen where
  | a0 | a1 | a2 | b0 | b1 | b2
  deriving DecidableEq, Repr

def Gen.isBob : Gen → Bool
  | .a0 | .a1 | .a2 => false
  | .b0 | .b1 | .b2 => true

def Gen.toNat : Gen → Nat
  | .a0 => 0 | .a1 => 1 | .a2 => 2
  | .b0 => 3 | .b1 => 4 | .b2 => 5

def Gen.lt (x y : Gen) : Bool :=
  x.toNat < y.toNat

/-- A word in the free monoid on {A_0, A_1, A_2, B_0, B_1, B_2}. -/
abbrev NcWord := List Gen

def wordLt : NcWord → NcWord → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a == b then wordLt as bs else Gen.lt a b

/-- Free-involution reduction within a single party (cancels adjacent equal generators). -/
def reduceParty (ls : NcWord) : NcWord :=
  let rec go (stack : NcWord) : NcWord → NcWord
    | [] => stack.reverse
    | x :: xs =>
        match stack with
        | top :: rest => if top == x then go rest xs else go (x :: top :: rest) xs
        | [] => go [x] xs
  go [] ls

/-- Canonical reduced word modulo A_i^2 = 1, B_j^2 = 1, and [A_i, B_j] = 0. -/
def canonWord (w : NcWord) : NcWord :=
  let alice := reduceParty (w.filter (fun g => !g.isBob))
  let bob := reduceParty (w.filter (fun g => g.isBob))
  alice ++ bob

/-- Adjoint (reversal within each commuting party) on words. -/
def adjWord (w : NcWord) : NcWord :=
  let alice := (w.filter (fun g => !g.isBob)).reverse
  let bob := (w.filter (fun g => g.isBob)).reverse
  alice ++ bob

/-- Canonical moment representative identifying w and w^dag. -/
def canonMom (w : NcWord) : NcWord :=
  let r := canonWord w
  let a := canonWord (adjWord r)
  if wordLt a r then a else r

/-- Canonical non-commutative product modulo A_i^2 = 1, B_j^2 = 1, [A_i, B_j] = 0. -/
def mulWord (u v : NcWord) : NcWord :=
  canonWord (u ++ v)

/-- Exact ordered commutative ring interface (instantiated by R, Q, Z, etc.). -/
structure OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  zero_le_one : le zero one
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

namespace OrderedCommRing

variable {R : Type} (r : OrderedCommRing R)

theorem add_zero (a : R) : r.add a r.zero = a := by
  rw [r.add_comm, r.zero_add]

theorem neg_add (a : R) : r.add (r.neg a) a = r.zero := by
  rw [r.add_comm, r.add_neg]

theorem mul_one (a : R) : r.mul a r.one = a := by
  rw [r.mul_comm, r.one_mul]

theorem right_distrib (a b c : R) : r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c) := by
  rw [r.mul_comm, r.left_distrib, r.mul_comm c a, r.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : r.add c a = r.add c b) : a = b := by
  have h1 : r.add (r.neg c) (r.add c a) = r.add (r.neg c) (r.add c b) :=
    congrArg (r.add (r.neg c)) h
  rw [← r.add_assoc, ← r.add_assoc, r.neg_add, r.zero_add, r.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : r.mul a r.zero = r.zero := by
  have h : r.add (r.mul a r.zero) (r.mul a r.zero) = r.add (r.mul a r.zero) r.zero := by
    rw [← r.left_distrib, r.zero_add, r.add_zero]
  exact r.add_left_cancel h

theorem zero_mul (a : R) : r.mul r.zero a = r.zero := by
  rw [r.mul_comm, r.mul_zero]

theorem neg_unique {a b : R} (h : r.add a b = r.zero) : b = r.neg a := by
  have h1 : r.add a b = r.add a (r.neg a) := by rw [h, r.add_neg]
  exact r.add_left_cancel h1

theorem neg_zero : r.neg r.zero = r.zero :=
  (r.neg_unique (r.zero_add r.zero)).symm

theorem neg_neg (a : R) : r.neg (r.neg a) = a :=
  (r.neg_unique (r.neg_add a)).symm

theorem neg_add_distrib (a b : R) : r.neg (r.add a b) = r.add (r.neg a) (r.neg b) := by
  apply (r.neg_unique _).symm
  calc
    r.add (r.add a b) (r.add (r.neg a) (r.neg b))
        = r.add a (r.add b (r.add (r.neg a) (r.neg b))) := r.add_assoc _ _ _
    _ = r.add a (r.add (r.neg a) (r.add b (r.neg b))) := by
        rw [← r.add_assoc b (r.neg a), r.add_comm b (r.neg a), r.add_assoc]
    _ = r.add a (r.add (r.neg a) r.zero) := by rw [r.add_neg]
    _ = r.add a (r.neg a) := by rw [r.add_zero]
    _ = r.zero := r.add_neg a

theorem mul_neg (a b : R) : r.mul a (r.neg b) = r.neg (r.mul a b) := by
  apply r.neg_unique
  rw [← r.left_distrib, r.add_neg, r.mul_zero]

theorem neg_mul (a b : R) : r.mul (r.neg a) b = r.neg (r.mul a b) := by
  rw [r.mul_comm, r.mul_neg, r.mul_comm]

theorem neg_mul_neg (a b : R) : r.mul (r.neg a) (r.neg b) = r.mul a b := by
  rw [r.neg_mul, r.mul_neg, r.neg_neg]

theorem add_nonneg {a b : R} (ha : r.le r.zero a) (hb : r.le r.zero b) :
    r.le r.zero (r.add a b) := by
  have h1 : r.le (r.add a r.zero) (r.add a b) := r.add_le_add_left r.zero b a hb
  rw [r.add_zero] at h1
  exact r.le_trans r.zero a (r.add a b) ha h1

theorem le_of_sub_nonneg {a b : R} (h : r.le r.zero (r.add b (r.neg a))) : r.le a b := by
  have h1 := r.add_le_add_left r.zero (r.add b (r.neg a)) a h
  rw [r.add_zero, r.add_comm b (r.neg a), ← r.add_assoc, r.add_neg, r.zero_add] at h1
  exact h1

/-- Canonical embedding Nat -> R via repeated addition. -/
def ofNat (r : OrderedCommRing R) : Nat → R
  | 0 => r.zero
  | n + 1 => r.add (ofNat r n) r.one

theorem ofNat_add (m n : Nat) : r.ofNat (m + n) = r.add (r.ofNat m) (r.ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (r.add_zero _).symm
  | succ k ih =>
      rw [Nat.add_succ]
      change r.add (r.ofNat (m + k)) r.one = r.add (r.ofNat m) (r.add (r.ofNat k) r.one)
      rw [ih, r.add_assoc]

theorem ofNat_mul (m n : Nat) : r.ofNat (m * n) = r.mul (r.ofNat m) (r.ofNat n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (r.mul_zero _).symm
  | succ k ih =>
      rw [Nat.mul_succ, r.ofNat_add, ih]
      change r.add (r.mul (r.ofNat m) (r.ofNat k)) (r.ofNat m) =
             r.mul (r.ofNat m) (r.add (r.ofNat k) r.one)
      rw [r.left_distrib, r.mul_one]

theorem ofNat_nonneg (n : Nat) : r.le r.zero (r.ofNat n) := by
  induction n with
  | zero => exact r.le_refl r.zero
  | succ k ih => exact r.add_nonneg ih r.zero_le_one

/-- Canonical ring homomorphism Int -> R. -/
def ofInt : Int → R
  | Int.ofNat n => r.ofNat n
  | Int.negSucc n => r.neg (r.ofNat (n + 1))

theorem ofInt_zero : r.ofInt 0 = r.zero := rfl

theorem ofInt_one : r.ofInt 1 = r.one := by
  change r.add r.zero r.one = r.one
  exact r.zero_add r.one

theorem ofInt_neg (z : Int) : r.ofInt (-z) = r.neg (r.ofInt z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact r.neg_zero.symm
      | succ k => rfl
  | negSucc n =>
      change r.ofNat (n + 1) = r.neg (r.neg (r.ofNat (n + 1)))
      exact (r.neg_neg _).symm

theorem ofNat_sub_cancel (a b : Nat) (h : b ≤ a) :
    r.add (r.ofNat a) (r.neg (r.ofNat b)) = r.ofNat (a - b) := by
  have heq : a = (a - b) + b := (Nat.sub_add_cancel h).symm
  conv => lhs; rw [heq, r.ofNat_add, r.add_assoc, r.add_neg, r.add_zero]

theorem ofInt_add (x y : Int) : r.ofInt (x + y) = r.add (r.ofInt x) (r.ofInt y) := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat b => exact r.ofNat_add a b
      | negSucc b =>
          change r.ofInt (Int.subNatNat a (b + 1)) = r.add (r.ofNat a) (r.neg (r.ofNat (b + 1)))
          unfold Int.subNatNat
          by_cases h : b + 1 ≤ a
          · have hzero : b + 1 - a = 0 := Nat.sub_eq_zero_of_le h
            rw [hzero]
            exact (r.ofNat_sub_cancel a (b + 1) h).symm
          · have hlt : a < b + 1 := Nat.lt_of_not_le h
            cases hsub : b + 1 - a with
            | zero => omega
            | succ k =>
                change r.neg (r.ofNat (k + 1)) = r.add (r.ofNat a) (r.neg (r.ofNat (b + 1)))
                rw [← hsub]
                have hle : a ≤ b + 1 := Nat.le_of_lt hlt
                have hc := r.ofNat_sub_cancel (b + 1) a hle
                rw [← hc, r.neg_add_distrib, r.neg_neg, r.add_comm]
  | negSucc a =>
      cases y with
      | ofNat b =>
          rw [Int.add_comm, r.add_comm]
          change r.ofInt (Int.subNatNat b (a + 1)) = r.add (r.ofNat b) (r.neg (r.ofNat (a + 1)))
          unfold Int.subNatNat
          by_cases h : a + 1 ≤ b
          · have hzero : a + 1 - b = 0 := Nat.sub_eq_zero_of_le h
            rw [hzero]
            exact (r.ofNat_sub_cancel b (a + 1) h).symm
          · have hlt : b < a + 1 := Nat.lt_of_not_le h
            cases hsub : a + 1 - b with
            | zero => omega
            | succ k =>
                change r.neg (r.ofNat (k + 1)) = r.add (r.ofNat b) (r.neg (r.ofNat (a + 1)))
                rw [← hsub]
                have hle : b ≤ a + 1 := Nat.le_of_lt hlt
                have hc := r.ofNat_sub_cancel (a + 1) b hle
                rw [← hc, r.neg_add_distrib, r.neg_neg, r.add_comm]
      | negSucc b =>
          have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
          rw [heq]
          change r.neg (r.ofNat (a + b + 1 + 1)) =
                 r.add (r.neg (r.ofNat (a + 1))) (r.neg (r.ofNat (b + 1)))
          have hnat : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
          rw [hnat, r.ofNat_add, r.neg_add_distrib]

theorem ofInt_mul (x y : Int) : r.ofInt (x * y) = r.mul (r.ofInt x) (r.ofInt y) := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat b => exact r.ofNat_mul a b
      | negSucc b =>
          change r.ofInt (-(Int.ofNat (a * (b + 1)))) = r.mul (r.ofNat a) (r.neg (r.ofNat (b + 1)))
          rw [r.ofInt_neg, r.mul_neg]
          exact congrArg r.neg (r.ofNat_mul a (b + 1))
  | negSucc a =>
      cases y with
      | ofNat b =>
          change r.ofInt (-(Int.ofNat ((a + 1) * b))) = r.mul (r.neg (r.ofNat (a + 1))) (r.ofNat b)
          rw [r.ofInt_neg, r.neg_mul]
          exact congrArg r.neg (r.ofNat_mul (a + 1) b)
      | negSucc b =>
          change r.ofNat ((a + 1) * (b + 1)) = r.mul (r.neg (r.ofNat (a + 1))) (r.neg (r.ofNat (b + 1)))
          rw [r.neg_mul_neg]
          exact r.ofNat_mul (a + 1) (b + 1)

theorem ofInt_nonneg {z : Int} (hz : 0 ≤ z) : r.le r.zero (r.ofInt z) := by
  cases z with
  | ofNat n => exact r.ofNat_nonneg n
  | negSucc n => omega

/-- Finite sum of a list of ring elements. -/
def sumList (r : OrderedCommRing R) : List R → R
  | [] => r.zero
  | x :: xs => r.add x (sumList r xs)

theorem sumList_append (xs ys : List R) :
    r.sumList (xs ++ ys) = r.add (r.sumList xs) (r.sumList ys) := by
  induction xs with
  | nil => exact (r.zero_add _).symm
  | cons x xs ih =>
      simp only [List.cons_append, sumList]
      rw [ih, r.add_assoc]

theorem sumList_map_add {α : Type} (xs : List α) (f g : α → R) :
    r.sumList (xs.map (fun a => r.add (f a) (g a))) =
    r.add (r.sumList (xs.map f)) (r.sumList (xs.map g)) := by
  induction xs with
  | nil => exact (r.zero_add _).symm
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      rw [ih]
      calc
        r.add (r.add (f x) (g x)) (r.add (r.sumList (xs.map f)) (r.sumList (xs.map g)))
            = r.add (f x) (r.add (g x) (r.add (r.sumList (xs.map f)) (r.sumList (xs.map g)))) :=
              r.add_assoc _ _ _
        _ = r.add (f x) (r.add (r.sumList (xs.map f)) (r.add (g x) (r.sumList (xs.map g)))) := by
              rw [← r.add_assoc (g x), r.add_comm (g x), r.add_assoc]
        _ = r.add (r.add (f x) (r.sumList (xs.map f))) (r.add (g x) (r.sumList (xs.map g))) :=
              (r.add_assoc _ _ _).symm

theorem sumList_mul_left {α : Type} (c : R) (xs : List α) (f : α → R) :
    r.mul c (r.sumList (xs.map f)) = r.sumList (xs.map (fun a => r.mul c (f a))) := by
  induction xs with
  | nil => exact r.mul_zero c
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      rw [r.left_distrib, ih]

theorem sumList_mul_right {α : Type} (xs : List α) (f : α → R) (c : R) :
    r.mul (r.sumList (xs.map f)) c = r.sumList (xs.map (fun a => r.mul (f a) c)) := by
  rw [r.mul_comm, r.sumList_mul_left]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [r.mul_comm c (f x), ih]

theorem sumList_nonneg {α : Type} (xs : List α) (f : α → R)
    (hf : ∀ a ∈ xs, r.le r.zero (f a)) :
    r.le r.zero (r.sumList (xs.map f)) := by
  induction xs with
  | nil => exact r.le_refl r.zero
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      apply r.add_nonneg
      · exact hf x (List.Mem.head _)
      · exact ih (fun a ha => hf a (List.Mem.tail _ ha))

theorem sumList_congr {α : Type} (xs : List α) (f g : α → R)
    (h : ∀ a ∈ xs, f a = g a) :
    r.sumList (xs.map f) = r.sumList (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      rw [h x (List.Mem.head _), ih (fun a ha => h a (List.Mem.tail _ ha))]

theorem sumList_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → R) :
    r.sumList (xs.map (fun a => r.sumList (ys.map (fun b => f a b)))) =
    r.sumList (ys.map (fun b => r.sumList (xs.map (fun a => f a b)))) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, sumList]
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
          simp only [List.map_cons, sumList]
          rw [r.zero_add, ← ihy]
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      rw [ih, ← r.sumList_map_add]

theorem sumList_ofInt_foldl {α : Type} (xs : List α) (f : α → Int) :
    r.ofInt (xs.foldl (fun acc a => acc + f a) 0) = r.sumList (xs.map (fun a => r.ofInt (f a))) := by
  have hgen : ∀ (init : Int) (ys : List α),
      r.ofInt (ys.foldl (fun acc a => acc + f a) init) =
      r.add (r.ofInt init) (r.sumList (ys.map (fun a => r.ofInt (f a)))) := by
    intro init ys
    induction ys generalizing init with
    | nil => exact (r.add_zero _).symm
    | cons y ys ih =>
        simp only [List.foldl_cons, List.map_cons, sumList]
        rw [ih (init + f y), r.ofInt_add, r.add_assoc]
  rw [hgen 0 xs, r.ofInt_zero, r.zero_add]

theorem sumList_zero {α : Type} (xs : List α) :
    r.sumList (xs.map (fun _ => r.zero)) = r.zero := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.map_cons, sumList]
      rw [r.zero_add, ih]

end OrderedCommRing

/-! ## Pair-List Regrouping via Exact Merge-Preserving Sum Lemma -/

def pairLe (a b : Nat × Nat) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else a.2 ≤ b.2

def mergePairsAux (x : Nat × Nat) (xs : List (Nat × Nat))
    (recXs : List (Nat × Nat) → List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => x :: xs
  | y :: ys =>
      if pairLe x y then x :: recXs (y :: ys)
      else y :: mergePairsAux x xs recXs ys

def mergePairs : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | x :: xs, ys => mergePairsAux x xs (mergePairs xs) ys

theorem sumList_mergePairs {R : Type} (r : OrderedCommRing R) (f : Nat × Nat → R)
    (xs ys : List (Nat × Nat)) :
    r.sumList ((mergePairs xs ys).map f) =
    r.add (r.sumList (xs.map f)) (r.sumList (ys.map f)) := by
  induction xs generalizing ys with
  | nil =>
      simp only [mergePairs, List.map_nil, OrderedCommRing.sumList]
      exact (r.zero_add _).symm
  | cons x xs ihx =>
      induction ys with
      | nil =>
          simp only [mergePairs, mergePairsAux, List.map_nil, OrderedCommRing.sumList]
          exact (r.add_zero _).symm
      | cons y ys ihy =>
          simp only [mergePairs, mergePairsAux]
          split
          · simp only [List.map_cons, OrderedCommRing.sumList]
            rw [ihx (y :: ys)]
            simp only [List.map_cons, OrderedCommRing.sumList]
            rw [r.add_assoc]
          · simp only [List.map_cons, OrderedCommRing.sumList]
            change r.add (f y) (r.sumList ((mergePairs (x :: xs) ys).map f)) = _
            rw [ihy]
            simp only [List.map_cons, OrderedCommRing.sumList]
            calc
              r.add (f y) (r.add (r.add (f x) (r.sumList (xs.map f))) (r.sumList (ys.map f)))
                  = r.add (r.add (f y) (r.add (f x) (r.sumList (xs.map f)))) (r.sumList (ys.map f)) :=
                    (r.add_assoc _ _ _).symm
              _ = r.add (r.add (r.add (f x) (r.sumList (xs.map f))) (f y)) (r.sumList (ys.map f)) := by
                    rw [r.add_comm (f y) (r.add (f x) (r.sumList (xs.map f)))]
              _ = r.add (r.add (f x) (r.sumList (xs.map f))) (r.add (f y) (r.sumList (ys.map f))) :=
                    r.add_assoc _ _ _

/-- Pairwise bottom-up balanced merge of a list of sorted pair lists. -/
def mergeStep : List (List (Nat × Nat)) → List (List (Nat × Nat))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergePairs x y :: mergeStep rest

theorem sumList_mergeStep {R : Type} (r : OrderedCommRing R) (f : Nat × Nat → R)
    (xss : List (List (Nat × Nat))) :
    r.sumList ((mergeStep xss).map (fun xs => r.sumList (xs.map f))) =
    r.sumList (xss.map (fun xs => r.sumList (xs.map f))) := by
  match xss with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
      simp only [mergeStep, List.map_cons, OrderedCommRing.sumList]
      rw [sumList_mergePairs, sumList_mergeStep r f rest, r.add_assoc]

def mergeAllAux : Nat → List (List (Nat × Nat)) → List (Nat × Nat)
  | 0, xss => xss.foldl mergePairs []
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | fuel + 1, xss => mergeAllAux fuel (mergeStep xss)

theorem sumList_mergeAllAux {R : Type} (r : OrderedCommRing R) (f : Nat × Nat → R)
    (fuel : Nat) (xss : List (List (Nat × Nat))) :
    r.sumList ((mergeAllAux fuel xss).map f) =
    r.sumList (xss.map (fun xs => r.sumList (xs.map f))) := by
  induction fuel generalizing xss with
  | zero =>
      unfold mergeAllAux
      have hfold : ∀ (init : List (Nat × Nat)) (yss : List (List (Nat × Nat))),
          r.sumList ((yss.foldl mergePairs init).map f) =
          r.add (r.sumList (init.map f)) (r.sumList (yss.map (fun xs => r.sumList (xs.map f)))) := by
        intro init yss
        induction yss generalizing init with
        | nil => exact (r.add_zero _).symm
        | cons xs rest ih =>
            simp only [List.foldl_cons, List.map_cons, OrderedCommRing.sumList]
            rw [ih (mergePairs init xs), sumList_mergePairs, r.add_assoc]
      rw [hfold [] xss]
      simp only [List.map_nil, OrderedCommRing.sumList]
      exact r.zero_add _
  | succ k ih =>
      cases xss with
      | nil => rfl
      | cons x rest =>
          cases rest with
          | nil =>
              simp only [mergeAllAux, List.map_cons, List.map_nil, OrderedCommRing.sumList]
              exact (r.add_zero _).symm
          | cons y tail =>
              unfold mergeAllAux
              rw [ih (mergeStep (x :: y :: tail)), sumList_mergeStep]

def mergeAll (xss : List (List (Nat × Nat))) : List (Nat × Nat) :=
  mergeAllAux 14 xss

theorem sumList_mergeAll {R : Type} (r : OrderedCommRing R) (f : Nat × Nat → R)
    (xss : List (List (Nat × Nat))) :
    r.sumList ((mergeAll xss).map f) =
    r.sumList (xss.map (fun xs => r.sumList (xs.map f))) :=
  sumList_mergeAllAux r f 14 xss

/-! ## Canonical Upper-Triangular Expansion of Any Square S^dag S -/

/-- Expansion of a single integer-coefficient square S^dag S evaluated under mu : NcWord -> R. -/
def evalSq {R : Type} (r : OrderedCommRing R) (mu : NcWord → R) (s : List (NcWord × Int)) : R :=
  r.sumList (s.map (fun (u, cu) =>
    r.sumList (s.map (fun (v, cv) =>
      r.mul (r.ofInt (cu * cv)) (mu (mulWord (adjWord u) v))))))

/-- Upper-triangular pairs of a list: every (i, j) with i <= j. -/
def upperPairsIdx : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 =>
      upperPairsIdx n ++ (List.range (n + 1)).map (fun i => (i, n))

/-- Row-major sorted upper-triangular pairs {(i, j) | 0 <= i <= j < n}. -/
def upperPairsRow (n : Nat) : List (Nat × Nat) :=
  let rec row (i j : Nat) (fuel : Nat) : List (Nat × Nat) :=
    match fuel with
    | 0 => []
    | f + 1 => (i, j) :: row i (j + 1) f
  let rec go (i : Nat) (fuel : Nat) : List (Nat × Nat) :=
    match fuel with
    | 0 => []
    | f + 1 => row i i (n - i) ++ go (i + 1) f
  go 0 n

/-- Upper-triangular decomposition of a square on a general indexed list `s : List (Nat × NcWord × Int)`:
    proves evalSq equals the sum over upper-triangular pairs (i <= j). -/
def upperSqSum {R : Type} (r : OrderedCommRing R) (mu : NcWord → R) :
    List (NcWord × Int) → R
  | [] => r.zero
  | (u, cu) :: rest =>
      let diag := r.mul (r.ofInt (cu * cu)) (mu (mulWord (adjWord u) u))
      let cross := r.sumList (rest.map (fun (v, cv) =>
        r.mul (r.ofInt (cu * cv))
          (r.add (mu (mulWord (adjWord u) v)) (mu (mulWord (adjWord v) u)))))
      r.add diag (r.add cross (upperSqSum r mu rest))

theorem evalSq_eq_upperSqSum {R : Type} (r : OrderedCommRing R) (mu : NcWord → R)
    (s : List (NcWord × Int)) :
    evalSq r mu s = upperSqSum r mu s := by
  induction s with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨u, cu⟩
      unfold evalSq
      simp only [List.map_cons, OrderedCommRing.sumList]
      -- Pull out the head term of the inner sum for each element of rest
      have htail :
          r.sumList (rest.map (fun (x : NcWord × Int) =>
            r.add (r.mul (r.ofInt (x.2 * cu)) (mu (mulWord (adjWord x.1) u)))
              (r.sumList (rest.map (fun (v : NcWord × Int) =>
                r.mul (r.ofInt (x.2 * v.2)) (mu (mulWord (adjWord x.1) v.1))))))) =
          r.add
            (r.sumList (rest.map (fun (x : NcWord × Int) =>
              r.mul (r.ofInt (cu * x.2)) (mu (mulWord (adjWord x.1) u)))))
            (evalSq r mu rest) := by
        rw [r.sumList_map_add]
        congr 1
        apply r.sumList_congr
        intro x _
        rw [Int.mul_comm x.2 cu]
      rw [htail, ih]
      change r.add (r.add (r.mul (r.ofInt (cu * cu)) (mu (mulWord (adjWord u) u)))
              (r.sumList (rest.map (fun v => r.mul (r.ofInt (cu * v.2)) (mu (mulWord (adjWord u) v.1))))))
            (r.add (r.sumList (rest.map (fun x => r.mul (r.ofInt (cu * x.2)) (mu (mulWord (adjWord x.1) u)))))
              (upperSqSum r mu rest)) =
          r.add (r.mul (r.ofInt (cu * cu)) (mu (mulWord (adjWord u) u)))
            (r.add (r.sumList (rest.map (fun (v, cv) =>
              r.mul (r.ofInt (cu * cv)) (r.add (mu (mulWord (adjWord u) v)) (mu (mulWord (adjWord v) u))))))
              (upperSqSum r mu rest))
      rw [r.add_assoc]
      congr 1
      rw [← r.add_assoc, ← r.sumList_map_add]
      congr 1
      apply r.sumList_congr
      intro x _
      rcases x with ⟨v, cv⟩
      exact (r.left_distrib _ _ _).symm

/-- Abstract commuting-operator quantum state over an ordered commutative ring R
    (e.g. R = Real for any finite- or infinite-dimensional Hilbert space in C_qc).
    For complex Hilbert-space states omega, taking mu(w) = Re(omega(w)) preserves
    omega(I_3322) and satisfies mu(w^dag) = mu(w) and mu(S^dag S) >= 0 identically. -/
structure QuantumState {R : Type} (r : OrderedCommRing R) where
  mu : NcWord → R
  mu_id : mu [] = r.one
  mu_canon : ∀ w, mu (canonWord w) = mu w
  mu_adj : ∀ w, mu (adjWord w) = mu w
  mu_sos_nonneg : ∀ (s : List (NcWord × Int)), r.le r.zero (evalSq r mu s)

namespace QuantumState

variable {R : Type} {r : OrderedCommRing R} (st : QuantumState r)

theorem mu_canonMom (w : NcWord) : st.mu (canonMom w) = st.mu w := by
  unfold canonMom
  dsimp only
  split
  · rw [st.mu_canon, st.mu_adj, st.mu_canon]
  · exact st.mu_canon w

/-- Exact evaluation of a 2-term DD square (w_i + sgn * w_j)^dag (w_i + sgn * w_j)
    when sgn in {-1, 1} and w_i^dag w_i = w_j^dag w_j = 1 and
    canonMom(w_i^dag w_j) = canonMom(w_j^dag w_i) = m. -/
theorem evalSq_dd_pair (wi wj m : NcWord) (sgn : Int)
    (hsgn : sgn * sgn = 1)
    (hii : mulWord (adjWord wi) wi = [])
    (hjj : mulWord (adjWord wj) wj = [])
    (hij : canonMom (mulWord (adjWord wi) wj) = m)
    (hji : canonMom (mulWord (adjWord wj) wi) = m) :
    evalSq r st.mu [(wi, 1), (wj, sgn)] =
    r.add (r.mul (r.ofInt 2) (st.mu [])) (r.mul (r.ofInt (2 * sgn)) (st.mu m)) := by
  rw [evalSq_eq_upperSqSum]
  simp only [upperSqSum, List.map_cons, List.map_nil, OrderedCommRing.sumList]
  rw [r.add_zero, r.add_zero, r.add_zero, hii, hjj, hsgn]
  have h1 : st.mu (mulWord (adjWord wi) wj) = st.mu m := by
    rw [← hij, st.mu_canonMom]
  have h2 : st.mu (mulWord (adjWord wj) wi) = st.mu m := by
    rw [← hji, st.mu_canonMom]
  rw [h1, h2]
  have hmul1 : (1 : Int) * 1 = 1 := rfl
  have hmuls : (1 : Int) * sgn = sgn := Int.one_mul sgn
  rw [hmul1, hmuls, r.ofInt_one, r.one_mul]
  have htwo : r.add (st.mu []) (st.mu []) = r.mul (r.ofInt 2) (st.mu []) := by
    have h2eq : (2 : Int) = 1 + 1 := rfl
    rw [h2eq, r.ofInt_add, r.ofInt_one, r.right_distrib, r.one_mul]
  have htwos : r.mul (r.ofInt sgn) (r.add (st.mu m) (st.mu m)) =
               r.mul (r.ofInt (2 * sgn)) (st.mu m) := by
    have h2eq : (2 : Int) * sgn = sgn + sgn := by omega
    rw [h2eq, r.ofInt_add, r.right_distrib, r.left_distrib]
  rw [r.add_comm (r.mul (r.ofInt sgn) (r.add (st.mu m) (st.mu m))) (st.mu []),
      ← r.add_assoc, htwo, htwos]

end QuantumState

/-- Exact integer-scaled (x 4) symmetric correlation form of the I_3322 Bell inequality:
    4 * I_3322^sym = -4 - A0 - A1 - B0 - B1
                     - A0 B0 - A0 B1 - A0 B2
                     - A1 B0 - A1 B1 + A1 B2
                     - A2 B0 + A2 B1. -/
def i3322Scaled4Terms : List (NcWord × Int) :=
  [ ([], -4)
  , ([.a0], -1), ([.a1], -1), ([.b0], -1), ([.b1], -1)
  , ([.a0, .b0], -1), ([.a0, .b1], -1), ([.a0, .b2], -1)
  , ([.a1, .b0], -1), ([.a1, .b1], -1), ([.a1, .b2], 1)
  , ([.a2, .b0], -1), ([.a2, .b1], 1)
  ]

/-- Evaluate 4 * omega(I_3322^sym) for any commuting-operator quantum state. -/
def evalI3322Scaled4 {R : Type} (r : OrderedCommRing R) (st : QuantumState r) : R :=
  r.sumList (i3322Scaled4Terms.map (fun (w, c) => r.mul (r.ofInt c) (st.mu w)))

/-! ## Binary Trie Lookup for O(8) Basis / Column Access in the Pure Kernel -/

inductive CTrie (α : Type) where
  | empty : CTrie α
  | leaf : α → CTrie α
  | node : CTrie α → CTrie α → CTrie α

def CTrie.get {α : Type} [Inhabited α] : Nat → Nat → CTrie α → α
  | 0, _, .leaf v => v
  | d + 1, k, .node l r =>
      if k % 2 == 0 then CTrie.get d (k / 2) l else CTrie.get d (k / 2) r
  | _, _, _ => default

/-- Exact integer triple dot product sum_k w_k * a_k * b_k (skipping zeros for speed). -/
def dot3 : List Int → List Int → List Int → Int → Int
  | [], [], [], acc => acc
  | w :: ws, a :: as, b :: bs, acc =>
      if a == 0 || b == 0 then dot3 ws as bs acc
      else dot3 ws as bs (acc + w * a * b)
  | _, _, _, acc => acc

/-- Exact equivalence between dot3 and a structural sum over index k. -/
theorem dot3_eq_sum {R : Type} (r : OrderedCommRing R)
    (ws as bs : List Int) (hlen1 : ws.length = as.length) (hlen2 : as.length = bs.length) :
    r.ofInt (dot3 ws as bs 0) =
    r.sumList ((List.zip ws (List.zip as bs)).map (fun (w, a, b) => r.ofInt (w * a * b))) := by
  have hgen : ∀ (init : Int) (wL aL bL : List Int),
      wL.length = aL.length → aL.length = bL.length →
      r.ofInt (dot3 wL aL bL init) =
      r.add (r.ofInt init)
        (r.sumList ((List.zip wL (List.zip aL bL)).map (fun (w, a, b) => r.ofInt (w * a * b)))) := by
    intro init wL
    induction wL generalizing init with
    | nil =>
        intro aL bL h1 h2
        cases aL with
        | nil =>
            cases bL with
            | nil =>
                simp only [dot3, List.zip_nil_left, List.map_nil, OrderedCommRing.sumList]
                exact (r.add_zero _).symm
            | cons _ _ => simp at h2
        | cons _ _ => simp at h1
    | cons w wt ih =>
        intro aL bL h1 h2
        cases aL with
        | nil => simp at h1
        | cons a atail =>
            cases bL with
            | nil => simp at h2
            | cons b btail =>
                simp only [List.length_cons, Nat.succ.injEq] at h1 h2
                simp only [dot3, List.zip_cons_cons, List.map_cons, OrderedCommRing.sumList]
                by_cases hz : (a == 0 || b == 0) = true
                · simp only [hz, ↓reduceIte]
                  have hab : w * a * b = 0 := by
                    simp only [Bool.or_eq_true, beq_iff_eq] at hz
                    rcases hz with rfl | rfl <;> omega
                  rw [ih init atail btail h1 h2, hab, r.ofInt_zero, r.zero_add]
                · simp only [Bool.not_eq_true] at hz
                  simp only [hz]
                  exact (by
                    change r.ofInt (dot3 wt atail btail (init + w * a * b)) = _
                    rw [ih (init + w * a * b) atail btail h1 h2, r.ofInt_add, r.add_assoc])
  rw [hgen 0 ws as bs hlen1 hlen2, r.ofInt_zero, r.zero_add]

/-- Evaluate the sum of primary-square Gram entries over a moment's cell list. -/
def evalMoment (ws : List Int) (ct : CTrie (List Int)) (cells : List (Nat × Nat)) : Int :=
  cells.foldl (fun acc (i, j) =>
    let v := dot3 ws (CTrie.get 8 i ct) (CTrie.get 8 j ct) 0
    acc + (if i == j then v else 2 * v)) 0

/-- Verify a batch of moment equations: 2 * evalMoment + ddContrib == target. -/
def checkMomentBatch (ws : List Int) (ct : CTrie (List Int))
    (batch : List (List (Nat × Nat) × Int × Int)) : Bool :=
  batch.all (fun (cells, ddVal, target) =>
    2 * evalMoment ws ct cells + ddVal == target)

end I3322
