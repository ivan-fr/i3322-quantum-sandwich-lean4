import I3322.RatQ

/-!
  Exact Finite-Dimensional Quantum Strategy Formalization Over `RatQ`
  and Parametric Soundness Proof for Pál-Vértesi Anti-Diagonal Pythagorean
  Block-Chain Strategies (`A_x^T = A_x`, `A_x^2 = I_d`, `B_y = A_y`).

  Proves that:
    1. Every `FiniteQuantumStrategy d` induces a valid `QuantumState ratRing`.
    2. Every valid Pythagorean block-chain `(blocks, psi)` yields a concrete
       `FiniteQuantumStrategy (2 * blocks.length + 1)`.
    3. If the pure-kernel checker `checkLowerBound blocks psi qDiag qOff tNum tDen`
       returns `true`, then `evalI3322Scaled4 ratRing S.toQuantumState >= 4 * tNum / tDen`.

  Zero external dependencies, zero sorry, zero native_decide.
-/

namespace I3322

/-- Bridge lemmas converting `RatQ.ratRing.*` operations to `RatQ.*`. -/
private theorem rr_zero : RatQ.ratRing.zero = RatQ.zero := rfl
private theorem rr_one : RatQ.ratRing.one = RatQ.one := rfl
private theorem rr_add (a b : RatQ) : RatQ.ratRing.add a b = RatQ.add a b := rfl
private theorem rr_mul (a b : RatQ) : RatQ.ratRing.mul a b = RatQ.mul a b := rfl
private theorem rr_neg (a : RatQ) : RatQ.ratRing.neg a = RatQ.neg a := rfl

/-- Finite sum over indices `0, 1, ..., d - 1` in `RatQ`. -/
def finSum (d : Nat) (f : Nat → RatQ) : RatQ :=
  RatQ.ratRing.sumList ((List.range d).map f)

theorem finSum_nil (f : Nat → RatQ) : finSum 0 f = RatQ.zero := rfl

theorem finSum_succ (k : Nat) (f : Nat → RatQ) :
    finSum (k + 1) f = RatQ.add (finSum k f) (f k) := by
  unfold finSum
  rw [List.range_succ, List.map_append, RatQ.ratRing.sumList_append]
  simp only [List.map_cons, List.map_nil, OrderedCommRing.sumList, rr_add, rr_zero, RatQ.add_zero]

theorem finSum_succ_left (k : Nat) (f : Nat → RatQ) :
    finSum (k + 1) f = RatQ.add (f 0) (finSum k (fun i => f (i + 1))) := by
  unfold finSum
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, OrderedCommRing.sumList]
  rfl

theorem finSum_congr (d : Nat) (f g : Nat → RatQ) (h : ∀ i, i < d → f i = g i) :
    finSum d f = finSum d g := by
  apply RatQ.ratRing.sumList_congr
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem finSum_add (d : Nat) (f g : Nat → RatQ) :
    finSum d (fun i => RatQ.add (f i) (g i)) = RatQ.add (finSum d f) (finSum d g) :=
  RatQ.ratRing.sumList_map_add (List.range d) f g

theorem finSum_mul_left (d : Nat) (c : RatQ) (f : Nat → RatQ) :
    RatQ.mul c (finSum d f) = finSum d (fun i => RatQ.mul c (f i)) :=
  RatQ.ratRing.sumList_mul_left c (List.range d) f

theorem finSum_mul_right (d : Nat) (f : Nat → RatQ) (c : RatQ) :
    RatQ.mul (finSum d f) c = finSum d (fun i => RatQ.mul (f i) c) :=
  RatQ.ratRing.sumList_mul_right (List.range d) f c

theorem finSum_comm (d₁ d₂ : Nat) (f : Nat → Nat → RatQ) :
    finSum d₁ (fun i => finSum d₂ (fun j => f i j)) =
    finSum d₂ (fun j => finSum d₁ (fun i => f i j)) :=
  RatQ.ratRing.sumList_comm (List.range d₁) (List.range d₂) f

theorem finSum_nonneg (d : Nat) (f : Nat → RatQ) (hf : ∀ i, i < d → RatQ.le RatQ.zero (f i)) :
    RatQ.le RatQ.zero (finSum d f) := by
  apply RatQ.ratRing.sumList_nonneg
  intro i hi
  exact hf i (List.mem_range.mp hi)

theorem finSum_zero (d : Nat) : finSum d (fun _ => RatQ.zero) = RatQ.zero := by
  induction d with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, RatQ.zero_add]

theorem finSum_neg (d : Nat) (f : Nat → RatQ) :
    RatQ.neg (finSum d f) = finSum d (fun i => RatQ.neg (f i)) := by
  induction d with
  | zero => exact RatQ.neg_zero
  | succ k ih => rw [finSum_succ, finSum_succ, RatQ.neg_add_distrib, ih]

theorem finSum_le_finSum (d : Nat) (f g : Nat → RatQ)
    (h : ∀ i, i < d → RatQ.le (f i) (g i)) :
    RatQ.le (finSum d f) (finSum d g) := by
  have hsub : ∀ i, i < d → RatQ.le RatQ.zero (RatQ.add (g i) (RatQ.neg (f i))) := by
    intro i hi
    have h1 := RatQ.add_le_add_left (h i hi) (RatQ.neg (f i))
    rw [RatQ.add_left_neg, RatQ.add_comm] at h1
    exact h1
  have hsum := finSum_nonneg d (fun i => RatQ.add (g i) (RatQ.neg (f i))) hsub
  rw [finSum_add, ← finSum_neg] at hsum
  exact RatQ.le_of_sub_nonneg hsum

/-- Helper: sum over `i < d` of a single delta peak at `t < d` picks out `f t`. -/
theorem finSum_ite_eq (d t : Nat) (ht : t < d) (f : Nat → RatQ) :
    finSum d (fun i => if i == t then f i else RatQ.zero) = f t := by
  induction d with
  | zero => omega
  | succ k ih =>
      rw [finSum_succ]
      by_cases htk : t = k
      · subst htk
        simp only [beq_self_eq_true, ↓reduceIte]
        have hz : finSum t (fun i => if i == t then f i else RatQ.zero) = RatQ.zero :=
          (finSum_congr t _ (fun _ => RatQ.zero) (fun i hi => by
            have hne : (i == t) = false := beq_false_of_ne (by omega)
            simp only [hne, Bool.false_eq_true, ↓reduceIte])).trans (finSum_zero t)
        rw [hz, RatQ.zero_add]
      · have hlt : t < k := by omega
        have hne : (k == t) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih hlt, RatQ.add_zero]

/-- Helper: sum over `i < d` of a delta peak with reversed equality `t == i`. -/
theorem finSum_ite_eq_rev (d t : Nat) (ht : t < d) (f : Nat → RatQ) :
    finSum d (fun i => if t == i then f i else RatQ.zero) = f t := by
  rw [← finSum_ite_eq d t ht f]
  apply finSum_congr
  intro i _
  by_cases h : i = t
  · subst h; simp
  · have h1 : (i == t) = false := beq_false_of_ne h
    have h2 : (t == i) = false := beq_false_of_ne (Ne.symm h)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- Splitting a finite sum over `2 * m + 1` into `m` pairs `(2j, 2j+1)` plus the last index `2m`. -/
theorem finSum_two_mul_succ (m : Nat) (f : Nat → RatQ) :
    finSum (2 * m + 1) f =
    RatQ.add (finSum m (fun j => RatQ.add (f (2 * j)) (f (2 * j + 1)))) (f (2 * m)) := by
  induction m with
  | zero =>
      rw [Nat.mul_zero, Nat.zero_add, finSum_succ, finSum_nil, finSum_nil]
  | succ k ih =>
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h1, finSum_succ, finSum_succ, ih, finSum_succ, h2k]
      rw [RatQ.add_assoc (finSum k _)]

/-- Inner product on the bipartite Hilbert space `Q^d ⊗ Q^d`. -/
def innerProd (d : Nat) (f g : Nat → Nat → RatQ) : RatQ :=
  finSum d (fun i => finSum d (fun j => RatQ.mul (f i j) (g i j)))

theorem innerProd_comm (d : Nat) (f g : Nat → Nat → RatQ) :
    innerProd d f g = innerProd d g f := by
  unfold innerProd
  apply finSum_congr
  intro i _
  apply finSum_congr
  intro j _
  exact RatQ.mul_comm _ _

theorem innerProd_congr_right (d : Nat) (f g₁ g₂ : Nat → Nat → RatQ)
    (h : ∀ i j, i < d → j < d → g₁ i j = g₂ i j) :
    innerProd d f g₁ = innerProd d f g₂ := by
  unfold innerProd
  apply finSum_congr
  intro i hi
  apply finSum_congr
  intro j hj
  rw [h i j hi hj]

theorem innerProd_self_nonneg (d : Nat) (f : Nat → Nat → RatQ) :
    RatQ.le RatQ.zero (innerProd d f f) := by
  unfold innerProd
  apply finSum_nonneg
  intro i _
  apply finSum_nonneg
  intro j _
  exact RatQ.sq_nonneg (f i j)

/-- A concrete finite-dimensional bipartite quantum strategy in `Q^d ⊗ Q^d`:
    six real-symmetric involutions `A_0, A_1, A_2, B_0, B_1, B_2` (`M^T = M`, `M^2 = I_d`)
    and a nonzero pure state `|psi> ∈ Q^d ⊗ Q^d` with positive rational squared norm `normDen`. -/
structure FiniteQuantumStrategy (d : Nat) where
  A0 : Nat → Nat → RatQ
  A1 : Nat → Nat → RatQ
  A2 : Nat → Nat → RatQ
  B0 : Nat → Nat → RatQ
  B1 : Nat → Nat → RatQ
  B2 : Nat → Nat → RatQ
  psi : Nat → Nat → RatQ
  normDen : Int
  hnormPos : 0 < normDen
  hnormEq : innerProd d psi psi = RatQ.ofInt normDen
  hA0sym : ∀ i j, i < d → j < d → A0 i j = A0 j i
  hA1sym : ∀ i j, i < d → j < d → A1 i j = A1 j i
  hA2sym : ∀ i j, i < d → j < d → A2 i j = A2 j i
  hB0sym : ∀ i j, i < d → j < d → B0 i j = B0 j i
  hB1sym : ∀ i j, i < d → j < d → B1 i j = B1 j i
  hB2sym : ∀ i j, i < d → j < d → B2 i j = B2 j i
  hA0inv : ∀ i k, i < d → k < d → finSum d (fun j => RatQ.mul (A0 i j) (A0 j k)) = if i == k then RatQ.one else RatQ.zero
  hA1inv : ∀ i k, i < d → k < d → finSum d (fun j => RatQ.mul (A1 i j) (A1 j k)) = if i == k then RatQ.one else RatQ.zero
  hA2inv : ∀ i k, i < d → k < d → finSum d (fun j => RatQ.mul (A2 i j) (A2 j k)) = if i == k then RatQ.one else RatQ.zero
  hB0inv : ∀ i k, i < d → k < d → finSum d (fun j => RatQ.mul (B0 i j) (B0 j k)) = if i == k then RatQ.one else RatQ.zero
  hB1inv : ∀ i k, i < d → k < d → finSum d (fun j => RatQ.mul (B1 i j) (B1 j k)) = if i == k then RatQ.one else RatQ.zero
  hB2inv : ∀ i k, i < d → k < d → finSum d (fun j => RatQ.mul (B2 i j) (B2 j k)) = if i == k then RatQ.one else RatQ.zero

namespace FiniteQuantumStrategy

variable {d : Nat} (S : FiniteQuantumStrategy d)

def aliceMat : Gen → (Nat → Nat → RatQ)
  | .a0 => S.A0
  | .a1 => S.A1
  | .a2 => S.A2
  | _ => fun i j => if i == j then RatQ.one else RatQ.zero

def bobMat : Gen → (Nat → Nat → RatQ)
  | .b0 => S.B0
  | .b1 => S.B1
  | .b2 => S.B2
  | _ => fun i j => if i == j then RatQ.one else RatQ.zero

/-- Action of a single generator `(A_x ⊗ I)` or `(I ⊗ B_y)` on a bipartite vector `f : Q^d ⊗ Q^d`. -/
def applyGen (g : Gen) (f : Nat → Nat → RatQ) (i j : Nat) : RatQ :=
  if g.isBob then
    finSum d (fun k => RatQ.mul (S.bobMat g j k) (f i k))
  else
    finSum d (fun k => RatQ.mul (S.aliceMat g i k) (f k j))

/-- Action of a word `w` on `f`: `(g_1 g_2 ... g_r) |f> = g_1 (g_2 (... (g_r |f>)))`. -/
def applyWord (w : NcWord) (f : Nat → Nat → RatQ) : Nat → Nat → RatQ :=
  w.foldr (S.applyGen) f

theorem applyWord_nil (f : Nat → Nat → RatQ) : S.applyWord [] f = f := rfl

theorem applyWord_cons (g : Gen) (w : NcWord) (f : Nat → Nat → RatQ) :
    S.applyWord (g :: w) f = S.applyGen g (S.applyWord w f) := rfl

theorem applyWord_append (u v : NcWord) (f : Nat → Nat → RatQ) :
    S.applyWord (u ++ v) f = S.applyWord u (S.applyWord v f) := by
  induction u with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.cons_append, applyWord_cons, ih]

private theorem aliceMat_sym (g : Gen) (hg : g.isBob = false) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.aliceMat g i j = S.aliceMat g j i := by
  cases g with
  | a0 => exact S.hA0sym i j hi hj
  | a1 => exact S.hA1sym i j hi hj
  | a2 => exact S.hA2sym i j hi hj
  | b0 | b1 | b2 => simp [Gen.isBob] at hg

private theorem bobMat_sym (g : Gen) (hg : g.isBob = true) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.bobMat g i j = S.bobMat g j i := by
  cases g with
  | b0 => exact S.hB0sym i j hi hj
  | b1 => exact S.hB1sym i j hi hj
  | b2 => exact S.hB2sym i j hi hj
  | a0 | a1 | a2 => simp [Gen.isBob] at hg

private theorem aliceMat_inv (g : Gen) (hg : g.isBob = false) (i k : Nat) (hi : i < d) (hk : k < d) :
    finSum d (fun j => RatQ.mul (S.aliceMat g i j) (S.aliceMat g j k)) =
    if i == k then RatQ.one else RatQ.zero := by
  cases g with
  | a0 => exact S.hA0inv i k hi hk
  | a1 => exact S.hA1inv i k hi hk
  | a2 => exact S.hA2inv i k hi hk
  | b0 | b1 | b2 => simp [Gen.isBob] at hg

private theorem bobMat_inv (g : Gen) (hg : g.isBob = true) (i k : Nat) (hi : i < d) (hk : k < d) :
    finSum d (fun j => RatQ.mul (S.bobMat g i j) (S.bobMat g j k)) =
    if i == k then RatQ.one else RatQ.zero := by
  cases g with
  | b0 => exact S.hB0inv i k hi hk
  | b1 => exact S.hB1inv i k hi hk
  | b2 => exact S.hB2inv i k hi hk
  | a0 | a1 | a2 => simp [Gen.isBob] at hg

theorem applyGen_congr (g : Gen) (f₁ f₂ : Nat → Nat → RatQ)
    (h : ∀ i j, i < d → j < d → f₁ i j = f₂ i j) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.applyGen g f₁ i j = S.applyGen g f₂ i j := by
  unfold applyGen
  split
  · apply finSum_congr; intro k hk; rw [h i k hi hk]
  · apply finSum_congr; intro k hk; rw [h k j hk hj]

theorem applyWord_congr (w : NcWord) (f₁ f₂ : Nat → Nat → RatQ)
    (h : ∀ i j, i < d → j < d → f₁ i j = f₂ i j) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.applyWord w f₁ i j = S.applyWord w f₂ i j := by
  induction w generalizing i j with
  | nil => exact h i j hi hj
  | cons g rest ih =>
      simp only [applyWord_cons]
      exact S.applyGen_congr g _ _ (fun a b ha hb => ih a b ha hb) i j hi hj

/-- Every generator acts as an exact involution on `Q^d ⊗ Q^d`: `g^2 |f> = |f>`. -/
theorem applyGen_inv (g : Gen) (f : Nat → Nat → RatQ) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.applyGen g (S.applyGen g f) i j = f i j := by
  unfold applyGen
  cases hg : g.isBob with
  | true =>
      simp only [↓reduceIte]
      have h1 : finSum d (fun k => RatQ.mul (S.bobMat g j k)
                  (finSum d (fun l => RatQ.mul (S.bobMat g k l) (f i l)))) =
                finSum d (fun k => finSum d (fun l =>
                  RatQ.mul (RatQ.mul (S.bobMat g j k) (S.bobMat g k l)) (f i l))) := by
        apply finSum_congr; intro k _
        rw [finSum_mul_left]
        apply finSum_congr; intro l _
        exact (RatQ.mul_assoc _ _ _).symm
      rw [h1, finSum_comm]
      have h2 : finSum d (fun l => finSum d (fun k =>
                  RatQ.mul (RatQ.mul (S.bobMat g j k) (S.bobMat g k l)) (f i l))) =
                finSum d (fun l => if j == l then f i l else RatQ.zero) := by
        apply finSum_congr; intro l hl
        rw [← finSum_mul_right, S.bobMat_inv g hg j l hj hl]
        split
        · exact RatQ.one_mul _
        · exact RatQ.zero_mul _
      rw [h2, finSum_ite_eq_rev d j hj (fun l => f i l)]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : finSum d (fun k => RatQ.mul (S.aliceMat g i k)
                  (finSum d (fun l => RatQ.mul (S.aliceMat g k l) (f l j)))) =
                finSum d (fun k => finSum d (fun l =>
                  RatQ.mul (RatQ.mul (S.aliceMat g i k) (S.aliceMat g k l)) (f l j))) := by
        apply finSum_congr; intro k _
        rw [finSum_mul_left]
        apply finSum_congr; intro l _
        exact (RatQ.mul_assoc _ _ _).symm
      rw [h1, finSum_comm]
      have h2 : finSum d (fun l => finSum d (fun k =>
                  RatQ.mul (RatQ.mul (S.aliceMat g i k) (S.aliceMat g k l)) (f l j))) =
                finSum d (fun l => if i == l then f l j else RatQ.zero) := by
        apply finSum_congr; intro l hl
        rw [← finSum_mul_right, S.aliceMat_inv g hg i l hi hl]
        split
        · exact RatQ.one_mul _
        · exact RatQ.zero_mul _
      rw [h2, finSum_ite_eq_rev d i hi (fun l => f l j)]

/-- Alice and Bob generators act on distinct tensor factors and therefore commute identically. -/
theorem applyGen_comm_ab (ga gb : Gen) (ha : ga.isBob = false) (hb : gb.isBob = true)
    (f : Nat → Nat → RatQ) (i j : Nat) :
    S.applyGen ga (S.applyGen gb f) i j = S.applyGen gb (S.applyGen ga f) i j := by
  unfold applyGen
  simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
  have hL : finSum d (fun k => RatQ.mul (S.aliceMat ga i k)
              (finSum d (fun l => RatQ.mul (S.bobMat gb j l) (f k l)))) =
            finSum d (fun k => finSum d (fun l =>
              RatQ.mul (S.aliceMat ga i k) (RatQ.mul (S.bobMat gb j l) (f k l)))) := by
    apply finSum_congr; intro k _; exact finSum_mul_left d _ _
  have hR : finSum d (fun l => RatQ.mul (S.bobMat gb j l)
              (finSum d (fun k => RatQ.mul (S.aliceMat ga i k) (f k l)))) =
            finSum d (fun l => finSum d (fun k =>
              RatQ.mul (S.bobMat gb j l) (RatQ.mul (S.aliceMat ga i k) (f k l)))) := by
    apply finSum_congr; intro l _; exact finSum_mul_left d _ _
  rw [hL, hR, finSum_comm]
  apply finSum_congr; intro l _
  apply finSum_congr; intro k _
  rw [← RatQ.mul_assoc, RatQ.mul_comm (S.aliceMat ga i k), RatQ.mul_assoc]

/-- Every generator is self-adjoint with respect to `innerProd d`. -/
theorem applyGen_selfAdj (g : Gen) (f h : Nat → Nat → RatQ) :
    innerProd d f (S.applyGen g h) = innerProd d (S.applyGen g f) h := by
  unfold innerProd applyGen
  cases hg : g.isBob with
  | true =>
      simp only [↓reduceIte]
      apply finSum_congr; intro i hi
      have hL : finSum d (fun j => RatQ.mul (f i j) (finSum d (fun k => RatQ.mul (S.bobMat g j k) (h i k)))) =
                finSum d (fun j => finSum d (fun k => RatQ.mul (RatQ.mul (S.bobMat g j k) (f i j)) (h i k))) := by
        apply finSum_congr; intro j _
        rw [finSum_mul_left]
        apply finSum_congr; intro k _
        rw [← RatQ.mul_assoc, RatQ.mul_comm (f i j)]
      rw [hL, finSum_comm]
      apply finSum_congr; intro k hk
      rw [← finSum_mul_right]
      congr 1
      apply finSum_congr; intro j hj
      rw [S.bobMat_sym g hg j k hj hk]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [finSum_comm d d (fun i j => RatQ.mul (f i j) _),
          finSum_comm d d (fun i j => RatQ.mul (finSum d _) _)]
      apply finSum_congr; intro j hj
      have hL : finSum d (fun i => RatQ.mul (f i j) (finSum d (fun k => RatQ.mul (S.aliceMat g i k) (h k j)))) =
                finSum d (fun i => finSum d (fun k => RatQ.mul (RatQ.mul (S.aliceMat g i k) (f i j)) (h k j))) := by
        apply finSum_congr; intro i _
        rw [finSum_mul_left]
        apply finSum_congr; intro k _
        rw [← RatQ.mul_assoc, RatQ.mul_comm (f i j)]
      rw [hL, finSum_comm]
      apply finSum_congr; intro k hk
      rw [← finSum_mul_right]
      congr 1
      apply finSum_congr; intro i hi
      rw [S.aliceMat_sym g hg i k hi hk]

/-- Reversal of a word equals its Hilbert-space adjoint. -/
theorem applyWord_reverse_adj (w : NcWord) (f h : Nat → Nat → RatQ) :
    innerProd d f (S.applyWord w h) = innerProd d (S.applyWord w.reverse f) h := by
  induction w generalizing f h with
  | nil => rfl
  | cons g rest ih =>
      simp only [applyWord_cons, List.reverse_cons, applyWord_append, applyWord_nil]
      rw [S.applyGen_selfAdj, ih]

/-- Sorting Alice generators before Bob generators preserves the operator action. -/
theorem applyWord_partition (w : NcWord) (f : Nat → Nat → RatQ) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.applyWord (w.filter (fun g => !g.isBob) ++ w.filter (fun g => g.isBob)) f i j =
    S.applyWord w f i j := by
  have hcommWord : ∀ (gb : Gen) (as : NcWord) (v : Nat → Nat → RatQ),
      gb.isBob = true → (∀ g ∈ as, g.isBob = false) →
      ∀ a b, a < d → b < d →
      S.applyWord as (S.applyGen gb v) a b = S.applyGen gb (S.applyWord as v) a b := by
    intro gb as
    induction as with
    | nil => intro _ _ _ _ _ _ _; rfl
    | cons ga tail ih =>
        intro v hgb has a b ha hb
        have hga : ga.isBob = false := has ga (List.Mem.head _)
        have htail : ∀ g ∈ tail, g.isBob = false := fun g hg => has g (List.Mem.tail _ hg)
        simp only [applyWord_cons]
        have h1 := S.applyGen_congr ga (S.applyWord tail (S.applyGen gb v))
                      (S.applyGen gb (S.applyWord tail v))
                      (fun x y hx hy => ih v hgb htail x y hx hy) a b ha hb
        rw [h1, S.applyGen_comm_ab ga gb hga hgb]
  induction w generalizing f i j with
  | nil => rfl
  | cons g rest ih =>
      cases hg : g.isBob with
      | false =>
          simp only [List.filter_cons, hg, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
                     List.cons_append, applyWord_cons]
          exact S.applyGen_congr g _ _ (fun a b ha hb => ih f a b ha hb) i j hi hj
      | true =>
          simp only [List.filter_cons, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     applyWord_append, applyWord_cons]
          have has : ∀ x ∈ rest.filter (fun x => !x.isBob), x.isBob = false := by
            intro x hx
            have hmem := (List.mem_filter.mp hx).2
            cases hxb : x.isBob <;> simp_all
          rw [hcommWord g (rest.filter (fun x => !x.isBob)) _ hg has i j hi hj]
          apply S.applyGen_congr g _ _ (fun a b ha hb => ?_) i j hi hj
          rw [← applyWord_append]
          exact ih f a b ha hb

/-- Free-involution reduction preserves the operator action on `Q^d ⊗ Q^d`. -/
theorem applyWord_reduceParty (w : NcWord) (f : Nat → Nat → RatQ) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.applyWord (reduceParty w) f i j = S.applyWord w f i j := by
  have hgo : ∀ (stack rem : NcWord) (v : Nat → Nat → RatQ) (a b : Nat),
      a < d → b < d →
      S.applyWord (reduceParty.go stack rem) v a b =
      S.applyWord (stack.reverse ++ rem) v a b := by
    intro stack rem
    induction rem generalizing stack with
    | nil =>
        intro v a b _ _
        simp only [reduceParty.go, List.append_nil]
    | cons x xs ih =>
        intro v a b ha hb
        cases stack with
        | nil =>
            simp only [reduceParty.go, List.reverse_nil, List.nil_append]
            rw [ih [x] v a b ha hb]
            rfl
        | cons top rest =>
            simp only [reduceParty.go]
            by_cases heq : (top == x) = true
            · have htx : top = x := beq_iff_eq.mp heq
              subst htx
              simp only [heq, ↓reduceIte]
              rw [ih rest v a b ha hb]
              simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
                         applyWord_append, applyWord_cons]
              apply S.applyWord_congr rest.reverse _ _ (fun p q hp hq => ?_) a b ha hb
              exact (S.applyGen_inv top (S.applyWord xs v) p q hp hq).symm
            · simp only [heq, Bool.false_eq_true, ↓reduceIte]
              rw [ih (x :: top :: rest) v a b ha hb]
              simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  exact hgo [] w f i j hi hj

theorem applyWord_canonWord (w : NcWord) (f : Nat → Nat → RatQ) (i j : Nat) (hi : i < d) (hj : j < d) :
    S.applyWord (canonWord w) f i j = S.applyWord w f i j := by
  unfold canonWord
  rw [applyWord_append]
  have h1 := S.applyWord_reduceParty (w.filter (fun g => !g.isBob))
               (S.applyWord (reduceParty (w.filter (fun g => g.isBob))) f) i j hi hj
  rw [h1]
  have h2 := S.applyWord_congr (w.filter (fun g => !g.isBob))
               (S.applyWord (reduceParty (w.filter (fun g => g.isBob))) f)
               (S.applyWord (w.filter (fun g => g.isBob)) f)
               (fun a b ha hb => S.applyWord_reduceParty _ f a b ha hb) i j hi hj
  rw [h2, ← applyWord_append]
  exact S.applyWord_partition w f i j hi hj

/-- Normalized quantum expectation value `mu(w) = <psi | w | psi> / <psi | psi>`. -/
def mu (w : NcWord) : RatQ :=
  RatQ.mul (innerProd d S.psi (S.applyWord w S.psi)) (RatQ.invPos S.normDen S.hnormPos)

theorem mu_id : S.mu [] = RatQ.one := by
  unfold mu
  rw [applyWord_nil, S.hnormEq]
  exact RatQ.mul_invPos_cancel S.normDen S.hnormPos

theorem mu_canon (w : NcWord) : S.mu (canonWord w) = S.mu w := by
  unfold mu
  congr 1
  exact innerProd_congr_right d S.psi _ _ (fun i j hi hj => S.applyWord_canonWord w S.psi i j hi hj)

theorem mu_adj (w : NcWord) : S.mu (adjWord w) = S.mu w := by
  unfold mu
  congr 1
  have hpart : innerProd d S.psi (S.applyWord w S.psi) =
               innerProd d S.psi (S.applyWord (w.filter (fun g => !g.isBob) ++ w.filter (fun g => g.isBob)) S.psi) :=
    (innerProd_congr_right d S.psi _ _ (fun i j hi hj => S.applyWord_partition w S.psi i j hi hj)).symm
  have hrhs : innerProd d S.psi (S.applyWord w S.psi) =
              innerProd d S.psi (S.applyWord ((w.filter (fun g => g.isBob)).reverse ++ (w.filter (fun g => !g.isBob)).reverse) S.psi) := by
    rw [hpart, S.applyWord_reverse_adj, innerProd_comm, List.reverse_append]
  rw [hrhs]
  unfold adjWord
  apply innerProd_congr_right d S.psi
  intro i j hi hj
  -- Commute Bob-reversed past Alice-reversed using applyWord_partition!
  have hfiltA : ((w.filter (fun g => g.isBob)).reverse ++ (w.filter (fun g => !g.isBob)).reverse).filter
                  (fun g => !g.isBob) = (w.filter (fun g => !g.isBob)).reverse := by
    rw [List.filter_append]
    have h1 : (w.filter (fun g => g.isBob)).reverse.filter (fun g => !g.isBob) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg
      have hm := (List.mem_filter.mp (List.mem_reverse.mp hg)).2
      simp [hm]
    have h2 : (w.filter (fun g => !g.isBob)).reverse.filter (fun g => !g.isBob) =
              (w.filter (fun g => !g.isBob)).reverse := by
      rw [List.filter_eq_self]
      intro g hg
      exact (List.mem_filter.mp (List.mem_reverse.mp hg)).2
    rw [h1, h2, List.nil_append]
  have hfiltB : ((w.filter (fun g => g.isBob)).reverse ++ (w.filter (fun g => !g.isBob)).reverse).filter
                  (fun g => g.isBob) = (w.filter (fun g => g.isBob)).reverse := by
    rw [List.filter_append]
    have h1 : (w.filter (fun g => g.isBob)).reverse.filter (fun g => g.isBob) =
              (w.filter (fun g => g.isBob)).reverse := by
      rw [List.filter_eq_self]
      intro g hg
      exact (List.mem_filter.mp (List.mem_reverse.mp hg)).2
    have h2 : (w.filter (fun g => !g.isBob)).reverse.filter (fun g => g.isBob) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg
      have hm := (List.mem_filter.mp (List.mem_reverse.mp hg)).2
      cases hb : g.isBob <;> simp_all
    rw [h1, h2, List.append_nil]
  have hp := S.applyWord_partition
    ((w.filter (fun g => g.isBob)).reverse ++ (w.filter (fun g => !g.isBob)).reverse)
    S.psi i j hi hj
  rw [hfiltA, hfiltB] at hp
  exact hp

/-- Positivity of every NC square `S^dag S` under `mu`: equals `|| S |psi> ||^2 / || |psi> ||^2 >= 0`. -/
theorem mu_sos_nonneg (s : List (NcWord × Int)) :
    RatQ.le RatQ.zero (evalSq RatQ.ratRing S.mu s) := by
  let vec : Nat → Nat → RatQ := fun i j =>
    RatQ.ratRing.sumList (s.map (fun (w, c) => RatQ.mul (RatQ.ofInt c) (S.applyWord w S.psi i j)))
  have heq : evalSq RatQ.ratRing S.mu s =
             RatQ.mul (innerProd d vec vec) (RatQ.invPos S.normDen S.hnormPos) := by
    unfold evalSq innerProd
    have hinner : ∀ (u v : NcWord),
        innerProd d (S.applyWord u S.psi) (S.applyWord v S.psi) =
        innerProd d S.psi (S.applyWord (mulWord (adjWord u) v) S.psi) := by
      intro u v
      have h1 : innerProd d (S.applyWord u S.psi) (S.applyWord v S.psi) =
                innerProd d (S.applyWord (u.filter (fun g => !g.isBob) ++ u.filter (fun g => g.isBob)) S.psi)
                            (S.applyWord v S.psi) := by
        rw [innerProd_comm]
        have hc := innerProd_congr_right d (S.applyWord v S.psi) _ _
          (fun i j hi hj => (S.applyWord_partition u S.psi i j hi hj).symm)
        rw [hc, innerProd_comm]
      rw [h1, innerProd_comm, S.applyWord_reverse_adj, innerProd_comm]
      -- Now LHS is innerProd d S.psi (S.applyWord ((uA ++ uB).reverse) (S.applyWord v S.psi))
      apply innerProd_congr_right d S.psi
      intro i j hi hj
      unfold mulWord
      rw [S.applyWord_canonWord _ _ i j hi hj, applyWord_append]
      -- Need S.applyWord (uA ++ uB).reverse (S.applyWord v S.psi) = S.applyWord (adjWord u) (S.applyWord v S.psi)
      rw [List.reverse_append]
      unfold adjWord
      have hfiltA : ((u.filter (fun g => g.isBob)).reverse ++ (u.filter (fun g => !g.isBob)).reverse).filter
                      (fun g => !g.isBob) = (u.filter (fun g => !g.isBob)).reverse := by
        rw [List.filter_append]
        have ha : (u.filter (fun g => g.isBob)).reverse.filter (fun g => !g.isBob) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g hg; have hm := (List.mem_filter.mp (List.mem_reverse.mp hg)).2; simp [hm]
        have hb : (u.filter (fun g => !g.isBob)).reverse.filter (fun g => !g.isBob) =
                  (u.filter (fun g => !g.isBob)).reverse := by
          rw [List.filter_eq_self]
          intro g hg; exact (List.mem_filter.mp (List.mem_reverse.mp hg)).2
        rw [ha, hb, List.nil_append]
      have hfiltB : ((u.filter (fun g => g.isBob)).reverse ++ (u.filter (fun g => !g.isBob)).reverse).filter
                      (fun g => g.isBob) = (u.filter (fun g => g.isBob)).reverse := by
        rw [List.filter_append]
        have ha : (u.filter (fun g => g.isBob)).reverse.filter (fun g => g.isBob) =
                  (u.filter (fun g => g.isBob)).reverse := by
          rw [List.filter_eq_self]
          intro g hg; exact (List.mem_filter.mp (List.mem_reverse.mp hg)).2
        have hb : (u.filter (fun g => !g.isBob)).reverse.filter (fun g => g.isBob) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g hg; have hm := (List.mem_filter.mp (List.mem_reverse.mp hg)).2
          cases hgb : g.isBob <;> simp_all
        rw [ha, hb, List.append_nil]
      have hp := S.applyWord_partition
        ((u.filter (fun g => g.isBob)).reverse ++ (u.filter (fun g => !g.isBob)).reverse)
        (S.applyWord v S.psi) i j hi hj
      rw [hfiltA, hfiltB] at hp
      exact hp.symm
    -- Expand bilinearity of innerProd d vec vec
    have hbilin :
        finSum d (fun i => finSum d (fun j => RatQ.mul (vec i j) (vec i j))) =
        RatQ.ratRing.sumList (s.map (fun (u, cu) =>
          RatQ.ratRing.sumList (s.map (fun (v, cv) =>
            RatQ.mul (RatQ.ofInt (cu * cv)) (innerProd d (S.applyWord u S.psi) (S.applyWord v S.psi)))))) := by
      have hexp : ∀ i j, RatQ.mul (vec i j) (vec i j) =
          RatQ.ratRing.sumList (s.map (fun (u, cu) =>
            RatQ.ratRing.sumList (s.map (fun (v, cv) =>
              RatQ.mul (RatQ.ofInt (cu * cv))
                (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))) := by
        intro i j
        change RatQ.ratRing.mul (vec i j) (vec i j) = _
        dsimp only [vec]
        rw [RatQ.ratRing.sumList_mul_right]
        apply RatQ.ratRing.sumList_congr
        intro uc _
        rcases uc with ⟨u, cu⟩
        rw [RatQ.ratRing.sumList_mul_left]
        apply RatQ.ratRing.sumList_congr
        intro vc _
        rcases vc with ⟨v, cv⟩
        change RatQ.mul (RatQ.mul (RatQ.ofInt cu) (S.applyWord u S.psi i j))
                        (RatQ.mul (RatQ.ofInt cv) (S.applyWord v S.psi i j)) = _
        rw [← RatQ.ofInt_mul_eq, RatQ.mul_assoc, ← RatQ.mul_assoc (S.applyWord u S.psi i j),
            RatQ.mul_comm (S.applyWord u S.psi i j) (RatQ.ofInt cv), RatQ.mul_assoc, ← RatQ.mul_assoc]
      have h1 : finSum d (fun i => finSum d (fun j => RatQ.mul (vec i j) (vec i j))) =
                finSum d (fun i => finSum d (fun j =>
                  RatQ.ratRing.sumList (s.map (fun (u, cu) =>
                    RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                      RatQ.mul (RatQ.ofInt (cu * cv))
                        (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))) := by
        apply finSum_congr; intro i _
        apply finSum_congr; intro j _
        exact hexp i j
      rw [h1]
      -- Swap outer finSum d (i), finSum d (j) inside sumList (u), sumList (v)
      unfold finSum
      rw [RatQ.ratRing.sumList_comm]
      have hswap1 :
          RatQ.ratRing.sumList ((List.range d).map (fun i =>
            RatQ.ratRing.sumList (s.map (fun (u, cu) =>
              RatQ.ratRing.sumList ((List.range d).map (fun j =>
                RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                  RatQ.mul (RatQ.ofInt (cu * cv))
                    (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))))) =
          RatQ.ratRing.sumList (s.map (fun (u, cu) =>
            RatQ.ratRing.sumList ((List.range d).map (fun i =>
              RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                RatQ.ratRing.sumList ((List.range d).map (fun j =>
                  RatQ.mul (RatQ.ofInt (cu * cv))
                    (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))))) := by
        rw [RatQ.ratRing.sumList_comm]
        apply RatQ.ratRing.sumList_congr
        intro uc _
        rcases uc with ⟨u, cu⟩
        apply RatQ.ratRing.sumList_congr
        intro i _
        exact RatQ.ratRing.sumList_comm (List.range d) s _
      -- Actually do it cleanly step by step:
      have hstep :
          RatQ.ratRing.sumList ((List.range d).map (fun j =>
            RatQ.ratRing.sumList ((List.range d).map (fun i =>
              RatQ.ratRing.sumList (s.map (fun (u, cu) =>
                RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                  RatQ.mul (RatQ.ofInt (cu * cv))
                    (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))))) =
          RatQ.ratRing.sumList (s.map (fun (u, cu) =>
            RatQ.ratRing.sumList (s.map (fun (v, cv) =>
              RatQ.mul (RatQ.ofInt (cu * cv))
                (innerProd d (S.applyWord u S.psi) (S.applyWord v S.psi)))))) := by
        have hA : ∀ j,
            RatQ.ratRing.sumList ((List.range d).map (fun i =>
              RatQ.ratRing.sumList (s.map (fun (u, cu) =>
                RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                  RatQ.mul (RatQ.ofInt (cu * cv))
                    (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))) =
            RatQ.ratRing.sumList (s.map (fun (u, cu) =>
              RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                RatQ.ratRing.sumList ((List.range d).map (fun i =>
                  RatQ.mul (RatQ.ofInt (cu * cv))
                    (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))) := by
          intro j
          rw [RatQ.ratRing.sumList_comm]
          apply RatQ.ratRing.sumList_congr
          intro uc _; rcases uc with ⟨u, cu⟩
          exact RatQ.ratRing.sumList_comm (List.range d) s _
        have hB :
            RatQ.ratRing.sumList ((List.range d).map (fun j =>
              RatQ.ratRing.sumList (s.map (fun (u, cu) =>
                RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                  RatQ.ratRing.sumList ((List.range d).map (fun i =>
                    RatQ.mul (RatQ.ofInt (cu * cv))
                      (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))))) =
            RatQ.ratRing.sumList (s.map (fun (u, cu) =>
              RatQ.ratRing.sumList (s.map (fun (v, cv) =>
                RatQ.ratRing.sumList ((List.range d).map (fun j =>
                  RatQ.ratRing.sumList ((List.range d).map (fun i =>
                    RatQ.mul (RatQ.ofInt (cu * cv))
                      (RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j)))))))))) := by
          rw [RatQ.ratRing.sumList_comm]
          apply RatQ.ratRing.sumList_congr
          intro uc _; rcases uc with ⟨u, cu⟩
          exact RatQ.ratRing.sumList_comm (List.range d) s _
        rw [RatQ.ratRing.sumList_congr (List.range d) _ _ (fun j _ => hA j), hB]
        apply RatQ.ratRing.sumList_congr
        intro uc _; rcases uc with ⟨u, cu⟩
        apply RatQ.ratRing.sumList_congr
        intro vc _; rcases vc with ⟨v, cv⟩
        dsimp only
        rw [RatQ.ratRing.sumList_comm]
        unfold innerProd finSum
        rw [← rr_mul, RatQ.ratRing.sumList_mul_left]
        apply RatQ.ratRing.sumList_congr
        intro i _
        exact (RatQ.ratRing.sumList_mul_left (RatQ.ofInt (cu * cv)) (List.range d)
          (fun j => RatQ.mul (S.applyWord u S.psi i j) (S.applyWord v S.psi i j))).symm
      exact hstep
    rw [hbilin]
    change _ = RatQ.ratRing.mul _ _
    rw [RatQ.ratRing.sumList_mul_right]
    apply RatQ.ratRing.sumList_congr
    intro uc _; rcases uc with ⟨u, cu⟩
    dsimp only
    rw [RatQ.ratRing.sumList_mul_right]
    apply RatQ.ratRing.sumList_congr
    intro vc _; rcases vc with ⟨v, cv⟩
    change RatQ.mul (RatQ.ratRing.ofInt (cu * cv)) (S.mu (mulWord (adjWord u) v)) =
           RatQ.mul (RatQ.mul (RatQ.ofInt (cu * cv)) (innerProd d (S.applyWord u S.psi) (S.applyWord v S.psi)))
                    (RatQ.invPos S.normDen S.hnormPos)
    unfold mu
    rw [RatQ.ofInt_eq, hinner u v, RatQ.mul_assoc]
  rw [heq]
  exact RatQ.mul_nonneg (innerProd_self_nonneg d vec) (RatQ.invPos_nonneg S.normDen S.hnormPos)

/-- Every finite-dimensional bipartite quantum strategy in `Q^d ⊗ Q^d` induces a valid
    commuting-operator `QuantumState` over `RatQ`. -/
def toQuantumState : QuantumState RatQ.ratRing where
  mu := S.mu
  mu_id := S.mu_id
  mu_canon := S.mu_canon
  mu_adj := S.mu_adj
  mu_sos_nonneg := S.mu_sos_nonneg

/-- Transport a `FiniteQuantumStrategy` along a propositional dimension equality without
    changing its induced `QuantumState`. -/
def castDim {d₁ d₂ : Nat} (h : d₁ = d₂) (S : FiniteQuantumStrategy d₁) : FiniteQuantumStrategy d₂ :=
  h ▸ S

theorem castDim_toQuantumState {d₁ d₂ : Nat} (h : d₁ = d₂) (S : FiniteQuantumStrategy d₁) :
    (S.castDim h).toQuantumState = S.toQuantumState := by
  cases h; rfl

end FiniteQuantumStrategy

/-! ## Parametric Construction & Soundness of Pál-Vértesi Pythagorean Block-Chain Strategies -/

/-- Exact integer scaling factor for floor-witness lower-bound verification (`10^20`). -/
def lowerScaleS : Int := 100000000000000000000

/-- Safe rational constructor (returns `0` if denominator is non-positive). -/
def safeRat (n d : Int) : RatQ :=
  if h : 0 < d then RatQ.mk n d h else RatQ.zero

/-- Check that a single Pythagorean block `(p, q, flip)` has positive denominator `q^2 + p^2 > 0`
    and satisfies `cn^2 + sn^2 = dn^2`. -/
def checkBlock (p q : Int) (fl : Bool) : Bool :=
  let cn := if fl then p * p - q * q else q * q - p * p
  let sn := if fl then -(2 * p * q) else 2 * p * q
  let dn := q * q + p * p
  decide (0 < dn) && decide (cn * cn + sn * sn == dn * dn)

def blkCn (b : Int × Int × Bool) : Int :=
  if b.2.2 then b.1 * b.1 - b.2.1 * b.2.1 else b.2.1 * b.2.1 - b.1 * b.1

def blkSn (b : Int × Int × Bool) : Int :=
  if b.2.2 then -(2 * b.1 * b.2.1) else 2 * b.1 * b.2.1

def blkDn (b : Int × Int × Bool) : Int :=
  b.2.1 * b.2.1 + b.1 * b.1

def blkC (blocks : List (Int × Int × Bool)) (j : Nat) : RatQ :=
  let b := blocks.getD j (0, 1, false)
  safeRat (blkCn b) (blkDn b)

def blkS (blocks : List (Int × Int × Bool)) (j : Nat) : RatQ :=
  let b := blocks.getD j (0, 1, false)
  safeRat (blkSn b) (blkDn b)

/-- Permutation involution for `A_2 = B_2`: fixes `0` and swaps `2j+1 <-> 2j+2`. -/
def swap2 (i : Nat) : Nat :=
  if i == 0 then 0 else if i % 2 == 1 then i + 1 else i - 1

theorem swap2_invol (i : Nat) : swap2 (swap2 i) = i := by
  unfold swap2
  by_cases h0 : i = 0
  · subst h0; rfl
  · have h0b : (i == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hodd : i % 2 = 1
    · have h1 : (i % 2 == 1) = true := beq_iff_eq.mpr hodd
      have hne0 : (i + 1 == 0) = false := beq_false_of_ne (by omega)
      have heven : ((i + 1) % 2 == 1) = false := beq_false_of_ne (by omega)
      simp only [h1, ↓reduceIte, hne0, heven, Bool.false_eq_true]
      omega
    · have h1 : (i % 2 == 1) = false := beq_false_of_ne hodd
      have hne0 : (i - 1 == 0) = false := beq_false_of_ne (by omega)
      have hodd2 : ((i - 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, hne0, hodd2]
      omega

theorem swap2_lt (m i : Nat) (hi : i < 2 * m + 1) : swap2 i < 2 * m + 1 := by
  unfold swap2
  by_cases h0 : i = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; omega
  · have h0b : (i == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hodd : (i % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      have ho : i % 2 = 1 := beq_iff_eq.mp hodd
      omega
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]; omega

/-- Block-diagonal matrix entry for `A_0` (`sgn = 1`) and `A_1` (`sgn = -1`). -/
def blockMat (blocks : List (Int × Int × Bool)) (sgn : Int) (i j : Nat) : RatQ :=
  let m := blocks.length
  if i == 2 * m && j == 2 * m then
    RatQ.ofInt (-1)
  else if i / 2 < m && j / 2 == i / 2 then
    if i % 2 == 0 then
      if j % 2 == 0 then blkC blocks (i / 2)
      else RatQ.mul (RatQ.ofInt sgn) (blkS blocks (i / 2))
    else
      if j % 2 == 0 then RatQ.mul (RatQ.ofInt sgn) (blkS blocks (i / 2))
      else RatQ.neg (blkC blocks (i / 2))
  else
    RatQ.zero

def swapMat (i j : Nat) : RatQ :=
  if j == swap2 i then RatQ.one else RatQ.zero

def antiDiagPsi (m : Nat) (psiL : List Int) (i j : Nat) : RatQ :=
  if i + j == 2 * m then RatQ.ofInt (psiL.getD i 0) else RatQ.zero

def buildSDiag : List (Int × Int × Bool) → List (Int × Int)
  | [] => [(-2, 1)]
  | b :: rest =>
      let cn := blkCn b
      let dn := blkDn b
      (2 * cn, dn) :: (-(2 * cn), dn) :: buildSDiag rest

def checkDiagAux : List (Int × Int) → List (Int × Int) → List Int → List Int → Int → Bool × Int
  | [], [], [], [], acc => (true, acc)
  | (na, da) :: r1, (nb, db) :: r2, pk :: r3, qk :: r4, acc =>
      let tnum := -(na * db + nb * da + na * nb) * pk * pk * lowerScaleS
      let tden := da * db
      if decide (0 < da) && decide (0 < db) && decide (qk * tden ≤ tnum) then
        checkDiagAux r1 r2 r3 r4 (acc + qk)
      else
        (false, 0)
  | _, _, _, _, _ => (false, 0)

def checkOffAux : List (Int × Int × Bool) → List Int → List Int → List Int → Int → Bool × Int
  | [], [_], [_], [], acc => (true, acc)
  | b :: rb, pa :: pb :: r1, pc :: pd :: r2, qj :: rq, acc =>
      let sn := blkSn b
      let dn := blkDn b
      let tnum := -4 * (pa * pb + pc * pd) * sn * lowerScaleS
      if decide (0 < dn) && decide (qj * dn ≤ tnum) then
        checkOffAux rb r1 r2 rq (acc + qj)
      else
        (false, 0)
  | _, _, _, _, _ => (false, 0)

def sumSq : List Int → Int → Int
  | [], acc => acc
  | x :: xs, acc => sumSq xs (acc + x * x)

def checkLowerBound (blocks : List (Int × Int × Bool)) (psiL qDiag qOff : List Int)
    (tNum tDen : Int) : Bool :=
  let sDiag := buildSDiag blocks
  let (okD, sumD) := checkDiagAux sDiag sDiag.reverse psiL qDiag 0
  let (okO, sumO) := checkOffAux blocks psiL psiL.reverse qOff 0
  let denomInt := sumSq psiL 0
  decide (0 < tDen) &&
  decide (0 < denomInt) &&
  decide (psiL.length == 2 * blocks.length + 1) &&
  blocks.all (fun (p, q, fl) => checkBlock p q fl) &&
  okD && okO &&
  decide ((sumD + sumO) * tDen ≥ (4 * tNum + 4 * tDen) * denomInt * lowerScaleS)

/-! ### Proofs That `blockMat` and `swapMat` Are Exact Real-Symmetric Involutions -/

theorem blkC_sq_add_blkS_sq (blocks : List (Int × Int × Bool))
    (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
    (j : Nat) (hj : j < blocks.length) :
    RatQ.add (RatQ.mul (blkC blocks j) (blkC blocks j))
             (RatQ.mul (blkS blocks j) (blkS blocks j)) = RatQ.one := by
  have hmem : blocks.getD j (0, 1, false) ∈ blocks := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have hchk := List.all_eq_true.mp hvalid _ hmem
  rcases hblk : blocks.getD j (0, 1, false) with ⟨p, q, fl⟩
  rw [hblk] at hchk
  unfold checkBlock at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨hdn, hpyth⟩
  unfold blkC blkS safeRat blkCn blkSn blkDn
  rw [hblk]
  dsimp only
  simp only [hdn, ↓reduceDIte]
  rw [RatQ.mk_mul_mk, RatQ.mk_mul_mk, RatQ.mk_add_mk_same_den]
  apply RatQ.mk_eq_mk
  change _ * 1 = 1 * ((q * q + p * p) * (q * q + p * p))
  rw [Int.mul_one, Int.one_mul]
  exact hpyth

theorem blockMat_sym (blocks : List (Int × Int × Bool)) (sgn : Int) (i j : Nat) :
    blockMat blocks sgn i j = blockMat blocks sgn j i := by
  unfold blockMat
  dsimp only
  by_cases hend : i = 2 * blocks.length ∧ j = 2 * blocks.length
  · rcases hend with ⟨rfl, rfl⟩; simp
  · have h1 : (i == 2 * blocks.length && j == 2 * blocks.length) = false := by
      cases hia : (i == 2 * blocks.length) <;> cases hjb : (j == 2 * blocks.length) <;> simp_all
    have h2 : (j == 2 * blocks.length && i == 2 * blocks.length) = false := by
      cases hia : (i == 2 * blocks.length) <;> cases hjb : (j == 2 * blocks.length) <;> simp_all
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    by_cases hblk : i / 2 < blocks.length ∧ j / 2 = i / 2
    · rcases hblk with ⟨hlt, heq⟩
      have ha : (i / 2 < blocks.length && j / 2 == i / 2) = true := by
        simp [hlt, heq]
      have hb : (j / 2 < blocks.length && i / 2 == j / 2) = true := by
        simp [heq, hlt]
      simp only [heq]
      by_cases hi : (i % 2 == 0) = true <;> by_cases hj : (j % 2 == 0) = true <;>
        simp only [hi, hj, Bool.false_eq_true, ↓reduceIte]
    · have ha : (i / 2 < blocks.length && j / 2 == i / 2) = false := by
        cases h : (i / 2 < blocks.length && j / 2 == i / 2) with
        | false => rfl
        | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            exact absurd h hblk
      have hb : (j / 2 < blocks.length && i / 2 == j / 2) = false := by
        cases h : (j / 2 < blocks.length && i / 2 == j / 2) with
        | false => rfl
        | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            exact absurd ⟨by omega, h.2.symm⟩ hblk
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]

theorem blockMat_inv (blocks : List (Int × Int × Bool)) (sgn : Int)
    (hsgn : sgn * sgn = 1)
    (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
    (i k : Nat) (hi : i < 2 * blocks.length + 1) (hk : k < 2 * blocks.length + 1) :
    finSum (2 * blocks.length + 1) (fun j => RatQ.mul (blockMat blocks sgn i j) (blockMat blocks sgn j k)) =
    if i == k then RatQ.one else RatQ.zero := by
  by_cases him : i = 2 * blocks.length
  · subst him
    have hsum : finSum (2 * blocks.length + 1) (fun j => RatQ.mul (blockMat blocks sgn (2 * blocks.length) j) (blockMat blocks sgn j k)) =
                finSum (2 * blocks.length + 1) (fun j => if j == 2 * blocks.length then
                  RatQ.mul (RatQ.ofInt (-1)) (blockMat blocks sgn (2 * blocks.length) k) else RatQ.zero) := by
      apply finSum_congr
      intro j hj
      by_cases hjm : j = 2 * blocks.length
      · subst hjm
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold blockMat; dsimp only
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · have hne : (j == 2 * blocks.length) = false := beq_false_of_ne hjm
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        unfold blockMat; dsimp only
        have hlt : ¬(2 * blocks.length / 2 < blocks.length) := by omega
        simp only [hne, Bool.and_false, hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact RatQ.zero_mul _
    rw [hsum, finSum_ite_eq (2 * blocks.length + 1) (2 * blocks.length) (by omega)]
    by_cases hkm : k = 2 * blocks.length
    · subst hkm
      simp only [beq_self_eq_true, ↓reduceIte]
      unfold blockMat; dsimp only
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [RatQ.ofInt_mul_eq]; rfl
    · have hne1 : (2 * blocks.length == k) = false := beq_false_of_ne (Ne.symm hkm)
      have hne2 : (k == 2 * blocks.length) = false := beq_false_of_ne hkm
      simp only [hne1, Bool.false_eq_true, ↓reduceIte]
      unfold blockMat; dsimp only
      have hlt : ¬(2 * blocks.length / 2 < blocks.length) := by omega
      simp only [hne2, Bool.and_false, hlt, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.mul_zero _
  · have hilt : i / 2 < blocks.length := by omega
    let b := i / 2
    -- Only j = 2*b and j = 2*b + 1 can contribute!
    have hsplit :
        finSum (2 * blocks.length + 1) (fun j => RatQ.mul (blockMat blocks sgn i j) (blockMat blocks sgn j k)) =
        RatQ.add (RatQ.mul (blockMat blocks sgn i (2 * b)) (blockMat blocks sgn (2 * b) k))
                 (RatQ.mul (blockMat blocks sgn i (2 * b + 1)) (blockMat blocks sgn (2 * b + 1) k)) := by
      rw [finSum_two_mul_succ]
      have hlast : RatQ.mul (blockMat blocks sgn i (2 * blocks.length)) (blockMat blocks sgn (2 * blocks.length) k) = RatQ.zero := by
        unfold blockMat; dsimp only
        have hi1 : (i == 2 * blocks.length) = false := beq_false_of_ne him
        have hj1 : (2 * blocks.length / 2 == i / 2) = false := beq_false_of_ne (by omega)
        simp only [hi1, Bool.false_and, hj1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact RatQ.zero_mul _
      rw [hlast, RatQ.add_zero]
      have hpick :
          finSum blocks.length (fun r => RatQ.add (RatQ.mul (blockMat blocks sgn i (2 * r)) (blockMat blocks sgn (2 * r) k))
                                      (RatQ.mul (blockMat blocks sgn i (2 * r + 1)) (blockMat blocks sgn (2 * r + 1) k))) =
          finSum blocks.length (fun r => if r == b then
            RatQ.add (RatQ.mul (blockMat blocks sgn i (2 * r)) (blockMat blocks sgn (2 * r) k))
                     (RatQ.mul (blockMat blocks sgn i (2 * r + 1)) (blockMat blocks sgn (2 * r + 1) k))
            else RatQ.zero) := by
        apply finSum_congr
        intro r hr
        by_cases hrb : r = b
        · subst hrb; simp
        · have hne : (r == b) = false := beq_false_of_ne hrb
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hz0 : blockMat blocks sgn i (2 * r) = RatQ.zero := by
            unfold blockMat; dsimp only
            have hi1 : (i == 2 * blocks.length) = false := beq_false_of_ne him
            have hd1 : (2 * r / 2 == i / 2) = false := beq_false_of_ne (by omega)
            simp only [hi1, Bool.false_and, hd1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hz1 : blockMat blocks sgn i (2 * r + 1) = RatQ.zero := by
            unfold blockMat; dsimp only
            have hi1 : (i == 2 * blocks.length) = false := beq_false_of_ne him
            have hd1 : ((2 * r + 1) / 2 == i / 2) = false := beq_false_of_ne (by omega)
            simp only [hi1, Bool.false_and, hd1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hz0, hz1, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_add]
      rw [hpick, finSum_ite_eq blocks.length b hilt]
    rw [hsplit]
    by_cases hkb : k / 2 = b ∧ k < 2 * blocks.length
    · rcases hkb with ⟨hkbEq, hklt⟩
      have hsq := blkC_sq_add_blkS_sq blocks hvalid b hilt
      have hsgnSq : RatQ.mul (RatQ.ofInt sgn) (RatQ.ofInt sgn) = RatQ.one := by
        rw [RatQ.ofInt_mul_eq, hsgn]; rfl
      have hEntry : ∀ x y, x / 2 = b → y / 2 = b →
          blockMat blocks sgn x y =
          if x % 2 == 0 then
            if y % 2 == 0 then blkC blocks b else RatQ.mul (RatQ.ofInt sgn) (blkS blocks b)
          else
            if y % 2 == 0 then RatQ.mul (RatQ.ofInt sgn) (blkS blocks b) else RatQ.neg (blkC blocks b) := by
        intro x y hx hy
        unfold blockMat; dsimp only
        have hxm : (x == 2 * blocks.length) = false := beq_false_of_ne (by omega)
        have hcond : (decide (x / 2 < blocks.length) && y / 2 == x / 2) = true := by
          rw [hx, hy, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]; exact hilt
        rw [hxm]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hcond]; simp only [↓reduceIte, hx]
      rw [hEntry i (2 * b) rfl (by omega), hEntry (2 * b) k (by omega) hkbEq,
          hEntry i (2 * b + 1) rfl (by omega), hEntry (2 * b + 1) k (by omega) hkbEq]
      have h2be : (2 * b % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      have h2bo : ((2 * b + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
      simp only [h2be, h2bo, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i % 2 = 0 <;> by_cases hk0 : k % 2 = 0
      · have hik : (i == k) = true := beq_iff_eq.mpr (by omega)
        have hi0b : (i % 2 == 0) = true := beq_iff_eq.mpr hi0
        have hk0b : (k % 2 == 0) = true := beq_iff_eq.mpr hk0
        simp only [hik, hi0b, hk0b, ↓reduceIte]
        have hs : RatQ.mul (RatQ.mul (RatQ.ofInt sgn) (blkS blocks b))
                           (RatQ.mul (RatQ.ofInt sgn) (blkS blocks b)) =
                  RatQ.mul (blkS blocks b) (blkS blocks b) := by
          rw [RatQ.mul_assoc, ← RatQ.mul_assoc (blkS blocks b), RatQ.mul_comm (blkS blocks b) (RatQ.ofInt sgn),
              RatQ.mul_assoc, ← RatQ.mul_assoc (RatQ.ofInt sgn), hsgnSq, RatQ.one_mul]
        rw [hs, hsq]
      · have hik : (i == k) = false := beq_false_of_ne (by omega)
        have hi0b : (i % 2 == 0) = true := beq_iff_eq.mpr hi0
        have hk0b : (k % 2 == 0) = false := beq_false_of_ne hk0
        simp only [hik, hi0b, hk0b, Bool.false_eq_true, ↓reduceIte]
        rw [RatQ.mul_neg, RatQ.mul_comm (blkC blocks b)]
        exact RatQ.add_neg _
      · have hik : (i == k) = false := beq_false_of_ne (by omega)
        have hi0b : (i % 2 == 0) = false := beq_false_of_ne hi0
        have hk0b : (k % 2 == 0) = true := beq_iff_eq.mpr hk0
        simp only [hik, hi0b, hk0b, Bool.false_eq_true, ↓reduceIte]
        rw [RatQ.neg_mul, RatQ.mul_comm (blkC blocks b)]
        exact RatQ.add_neg _
      · have hik : (i == k) = true := beq_iff_eq.mpr (by omega)
        have hi0b : (i % 2 == 0) = false := beq_false_of_ne hi0
        have hk0b : (k % 2 == 0) = false := beq_false_of_ne hk0
        simp only [hik, hi0b, hk0b, Bool.false_eq_true, ↓reduceIte]
        rw [RatQ.neg_mul_neg]
        have hs : RatQ.mul (RatQ.mul (RatQ.ofInt sgn) (blkS blocks b))
                           (RatQ.mul (RatQ.ofInt sgn) (blkS blocks b)) =
                  RatQ.mul (blkS blocks b) (blkS blocks b) := by
          rw [RatQ.mul_assoc, ← RatQ.mul_assoc (blkS blocks b), RatQ.mul_comm (blkS blocks b) (RatQ.ofInt sgn),
              RatQ.mul_assoc, ← RatQ.mul_assoc (RatQ.ofInt sgn), hsgnSq, RatQ.one_mul]
        rw [hs, RatQ.add_comm, hsq]
    · have hik : (i == k) = false := beq_false_of_ne (by omega)
      simp only [hik, Bool.false_eq_true, ↓reduceIte]
      have hz0 : blockMat blocks sgn (2 * b) k = RatQ.zero := by
        unfold blockMat; dsimp only
        have h1 : (2 * b == 2 * blocks.length) = false := beq_false_of_ne (by omega)
        have h2 : (k / 2 == 2 * b / 2) = false := beq_false_of_ne (by omega)
        simp only [h1, Bool.false_and, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hz1 : blockMat blocks sgn (2 * b + 1) k = RatQ.zero := by
        unfold blockMat; dsimp only
        have h1 : (2 * b + 1 == 2 * blocks.length) = false := beq_false_of_ne (by omega)
        have h2 : (k / 2 == (2 * b + 1) / 2) = false := beq_false_of_ne (by omega)
        simp only [h1, Bool.false_and, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [hz0, hz1, RatQ.mul_zero, RatQ.mul_zero, RatQ.zero_add]

theorem swapMat_sym (i j : Nat) : swapMat i j = swapMat j i := by
  unfold swapMat
  by_cases h : j = swap2 i
  · subst h
    have hi : i = swap2 (swap2 i) := (swap2_invol i).symm
    simp [← hi]
  · have h1 : (j == swap2 i) = false := beq_false_of_ne h
    have h2 : (i == swap2 j) = false := by
      apply beq_false_of_ne
      intro heq
      apply h
      rw [heq, swap2_invol]
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem swapMat_inv (m i k : Nat) (hi : i < 2 * m + 1) (_hk : k < 2 * m + 1) :
    finSum (2 * m + 1) (fun j => RatQ.mul (swapMat i j) (swapMat j k)) =
    if i == k then RatQ.one else RatQ.zero := by
  have h1 : finSum (2 * m + 1) (fun j => RatQ.mul (swapMat i j) (swapMat j k)) =
            finSum (2 * m + 1) (fun j => if j == swap2 i then swapMat j k else RatQ.zero) := by
    apply finSum_congr
    intro j _
    unfold swapMat
    split
    · exact RatQ.one_mul _
    · exact RatQ.zero_mul _
  rw [h1, finSum_ite_eq (2 * m + 1) (swap2 i) (swap2_lt m i hi)]
  unfold swapMat
  rw [swap2_invol]
  by_cases h : i = k
  · subst h; simp
  · have h1 : (k == i) = false := beq_false_of_ne (Ne.symm h)
    have h2 : (i == k) = false := beq_false_of_ne h
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- Squared norm of `antiDiagPsi` equals `sumSq psiL 0`. -/
theorem antiDiagPsi_norm (psiL : List Int) (m : Nat) (hlen : psiL.length = 2 * m + 1) :
    innerProd (2 * m + 1) (antiDiagPsi m psiL) (antiDiagPsi m psiL) =
    RatQ.ofInt (sumSq psiL 0) := by
  have hinner :
      innerProd (2 * m + 1) (antiDiagPsi m psiL) (antiDiagPsi m psiL) =
      finSum (2 * m + 1) (fun i => RatQ.ofInt (psiL.getD i 0 * psiL.getD i 0)) := by
    unfold innerProd
    apply finSum_congr
    intro i hi
    have hrow :
        finSum (2 * m + 1) (fun j => RatQ.mul (antiDiagPsi m psiL i j) (antiDiagPsi m psiL i j)) =
        finSum (2 * m + 1) (fun j => if j == 2 * m - i then RatQ.ofInt (psiL.getD i 0 * psiL.getD i 0) else RatQ.zero) := by
      apply finSum_congr
      intro j hj
      unfold antiDiagPsi
      by_cases hij : j = 2 * m - i
      · have hsum : (i + j == 2 * m) = true := beq_iff_eq.mpr (by omega)
        have hjb : (j == 2 * m - i) = true := beq_iff_eq.mpr hij
        simp only [hsum, hjb, ↓reduceIte, RatQ.ofInt_mul_eq]
      · have hsum : (i + j == 2 * m) = false := beq_false_of_ne (by omega)
        have hjb : (j == 2 * m - i) = false := beq_false_of_ne hij
        simp only [hsum, hjb, Bool.false_eq_true, ↓reduceIte]
        exact RatQ.zero_mul _
    rw [hrow, finSum_ite_eq (2 * m + 1) (2 * m - i) (by omega)]
  rw [hinner]
  have hsumSq : ∀ (xs : List Int) (acc : Int),
      RatQ.ofInt (sumSq xs acc) =
      RatQ.add (RatQ.ofInt acc) (finSum xs.length (fun i => RatQ.ofInt (xs.getD i 0 * xs.getD i 0))) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        unfold sumSq finSum
        simp only [List.length_nil, List.range_zero, List.map_nil, OrderedCommRing.sumList]
        exact (RatQ.add_zero _).symm
    | cons x rest ih =>
        intro acc
        unfold sumSq
        rw [ih (acc + x * x), ← RatQ.ofInt_add_eq, RatQ.add_assoc]
        congr 1
        rw [List.length_cons, finSum_succ_left]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hsumSq psiL 0, ← hlen]
  exact (RatQ.zero_add _).symm

/-- Construct the concrete `(2 * blocks.length + 1)`-dimensional `FiniteQuantumStrategy`
    for any valid Pythagorean block-chain `(blocks, psiL)`. -/
def blockChainStrategy (blocks : List (Int × Int × Bool)) (psiL : List Int)
    (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
    (hlen : psiL.length = 2 * blocks.length + 1)
    (hpos : 0 < sumSq psiL 0) :
    FiniteQuantumStrategy (2 * blocks.length + 1) where
  A0 := blockMat blocks 1
  A1 := blockMat blocks (-1)
  A2 := swapMat
  B0 := blockMat blocks 1
  B1 := blockMat blocks (-1)
  B2 := swapMat
  psi := antiDiagPsi blocks.length psiL
  normDen := sumSq psiL 0
  hnormPos := hpos
  hnormEq := antiDiagPsi_norm psiL blocks.length hlen
  hA0sym := fun i j _ _ => blockMat_sym blocks 1 i j
  hA1sym := fun i j _ _ => blockMat_sym blocks (-1) i j
  hA2sym := fun i j _ _ => swapMat_sym i j
  hB0sym := fun i j _ _ => blockMat_sym blocks 1 i j
  hB1sym := fun i j _ _ => blockMat_sym blocks (-1) i j
  hB2sym := fun i j _ _ => swapMat_sym i j
  hA0inv := fun i k hi hk => blockMat_inv blocks 1 rfl hvalid i k hi hk
  hA1inv := fun i k hi hk => blockMat_inv blocks (-1) rfl hvalid i k hi hk
  hA2inv := fun i k hi hk => swapMat_inv blocks.length i k hi hk
  hB0inv := fun i k hi hk => blockMat_inv blocks 1 rfl hvalid i k hi hk
  hB1inv := fun i k hi hk => blockMat_inv blocks (-1) rfl hvalid i k hi hk
  hB2inv := fun i k hi hk => swapMat_inv blocks.length i k hi hk

/-! ### Exact Algebraic Reduction of `4 * <psi | I_3322 + 1 | psi>` to the Tridiagonal Sum -/

/-- Exact diagonal entry of `S_A = A_0 + A_1` at index `k < 2 * m + 1`. -/
def sDiagRat (blocks : List (Int × Int × Bool)) (k : Nat) : RatQ :=
  if k == 2 * blocks.length then RatQ.ofInt (-2)
  else if k % 2 == 0 then RatQ.mul (RatQ.ofInt 2) (blkC blocks (k / 2))
  else RatQ.mul (RatQ.ofInt (-2)) (blkC blocks (k / 2))

theorem blockMat_add_eq_sDiag (blocks : List (Int × Int × Bool)) (i j : Nat)
    (hi : i < 2 * blocks.length + 1) :
    RatQ.add (blockMat blocks 1 i j) (blockMat blocks (-1) i j) =
    if i == j then sDiagRat blocks i else RatQ.zero := by
  unfold blockMat sDiagRat; dsimp only
  by_cases him : i = 2 * blocks.length
  · subst him
    by_cases hjm : j = 2 * blocks.length
    · subst hjm
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [RatQ.ofInt_add_eq]; rfl
    · have hjne : (j == 2 * blocks.length) = false := beq_false_of_ne hjm
      have hine : (2 * blocks.length == j) = false := beq_false_of_ne (Ne.symm hjm)
      have hlt : decide (2 * blocks.length / 2 < blocks.length) = false := decide_eq_false (by omega)
      simp only [hjne, hine, Bool.and_false, hlt, Bool.false_and,
                 Bool.false_eq_true, ↓reduceIte, RatQ.zero_add]
  · have hilt : i / 2 < blocks.length := by omega
    have himb : (i == 2 * blocks.length) = false := beq_false_of_ne him
    simp only [himb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hblk : j / 2 = i / 2
    · have hcond : (decide (i / 2 < blocks.length) && j / 2 == i / 2) = true := by
        rw [hblk, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]; exact hilt
      simp only [hcond, ↓reduceIte]
      by_cases hi0 : i % 2 = 0 <;> by_cases hj0 : j % 2 = 0
      · have hij : (i == j) = true := beq_iff_eq.mpr (by omega)
        have hi0b : (i % 2 == 0) = true := beq_iff_eq.mpr hi0
        have hj0b : (j % 2 == 0) = true := beq_iff_eq.mpr hj0
        simp only [hij, hi0b, hj0b, ↓reduceIte]
        have h2 : RatQ.ofInt 2 = RatQ.add RatQ.one RatQ.one := (RatQ.ofInt_add_eq 1 1).symm
        rw [h2, RatQ.right_distrib, RatQ.one_mul]
      · have hij : (i == j) = false := beq_false_of_ne (by omega)
        have hi0b : (i % 2 == 0) = true := beq_iff_eq.mpr hi0
        have hj0b : (j % 2 == 0) = false := beq_false_of_ne hj0
        simp only [hij, hi0b, hj0b, Bool.false_eq_true, ↓reduceIte]
        have h1 : RatQ.ofInt 1 = RatQ.one := rfl
        have hm1 : RatQ.ofInt (-1) = RatQ.neg RatQ.one := (RatQ.ofInt_neg_eq 1).symm
        rw [h1, hm1, RatQ.one_mul, RatQ.neg_mul, RatQ.one_mul, RatQ.add_neg]
      · have hij : (i == j) = false := beq_false_of_ne (by omega)
        have hi0b : (i % 2 == 0) = false := beq_false_of_ne hi0
        have hj0b : (j % 2 == 0) = true := beq_iff_eq.mpr hj0
        simp only [hij, hi0b, hj0b, Bool.false_eq_true, ↓reduceIte]
        have h1 : RatQ.ofInt 1 = RatQ.one := rfl
        have hm1 : RatQ.ofInt (-1) = RatQ.neg RatQ.one := (RatQ.ofInt_neg_eq 1).symm
        rw [h1, hm1, RatQ.one_mul, RatQ.neg_mul, RatQ.one_mul, RatQ.add_neg]
      · have hij : (i == j) = true := beq_iff_eq.mpr (by omega)
        have hi0b : (i % 2 == 0) = false := beq_false_of_ne hi0
        have hj0b : (j % 2 == 0) = false := beq_false_of_ne hj0
        simp only [hij, hi0b, hj0b, Bool.false_eq_true, ↓reduceIte]
        have hm2 : RatQ.ofInt (-2) = RatQ.add (RatQ.neg RatQ.one) (RatQ.neg RatQ.one) := by
          have h1 : RatQ.neg RatQ.one = RatQ.ofInt (-1) := RatQ.ofInt_neg_eq 1
          rw [h1, RatQ.ofInt_add_eq]; rfl
        rw [hm2, RatQ.right_distrib, RatQ.neg_mul, RatQ.one_mul]
    · have hcond : (decide (i / 2 < blocks.length) && j / 2 == i / 2) = false := by
        have hne : (j / 2 == i / 2) = false := beq_false_of_ne hblk
        simp [hne]
      have hij : (i == j) = false := beq_false_of_ne (by omega)
      simp only [hcond, hij, Bool.false_eq_true, ↓reduceIte, RatQ.zero_add]

theorem blockMat_sub_eq_diff (blocks : List (Int × Int × Bool)) (i j : Nat)
    (hi : i < 2 * blocks.length + 1) :
    RatQ.add (blockMat blocks 1 i j) (RatQ.neg (blockMat blocks (-1) i j)) =
    if i / 2 < blocks.length && j / 2 == i / 2 && (i % 2 != j % 2) then
      RatQ.mul (RatQ.ofInt 2) (blkS blocks (i / 2))
    else RatQ.zero := by
  unfold blockMat; dsimp only
  by_cases him : i = 2 * blocks.length
  · subst him
    have hlt : ¬(2 * blocks.length / 2 < blocks.length) := by omega
    by_cases hjm : j = 2 * blocks.length
    · subst hjm
      simp only [beq_self_eq_true, Bool.and_self, hlt, ↓reduceIte]
      exact RatQ.add_neg _
    · have hjne : (j == 2 * blocks.length) = false := beq_false_of_ne hjm
      simp only [hjne, Bool.and_false, hlt, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.add_neg _
  · have hilt : i / 2 < blocks.length := by omega
    have himb : (i == 2 * blocks.length) = false := beq_false_of_ne him
    simp only [himb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hblk : j / 2 = i / 2
    · have hcond : (i / 2 < blocks.length && j / 2 == i / 2) = true := by simp [hilt, hblk]
      simp only [hcond, Bool.true_and, ↓reduceIte]
      by_cases hi0 : i % 2 = 0 <;> by_cases hj0 : j % 2 = 0
      · have hi0b : (i % 2 == 0) = true := beq_iff_eq.mpr hi0
        have hj0b : (j % 2 == 0) = true := beq_iff_eq.mpr hj0
        have hne : (i % 2 != j % 2) = false := by simp [hi0, hj0]
        simp only [hi0b, hj0b, hne, Bool.false_eq_true, ↓reduceIte]
        exact RatQ.add_neg _
      · have hi0b : (i % 2 == 0) = true := beq_iff_eq.mpr hi0
        have hj0b : (j % 2 == 0) = false := beq_false_of_ne hj0
        have hne : (i % 2 != j % 2) = true := by
          have hj1 : j % 2 = 1 := by omega
          simp [hi0, hj1]
        simp only [hi0b, hj0b, hne, Bool.false_eq_true, ↓reduceIte]
        have h1 : RatQ.ofInt 1 = RatQ.one := rfl
        have hm1 : RatQ.ofInt (-1) = RatQ.neg RatQ.one := (RatQ.ofInt_neg_eq 1).symm
        have h2 : RatQ.ofInt 2 = RatQ.add RatQ.one RatQ.one := (RatQ.ofInt_add_eq 1 1).symm
        rw [h1, hm1, RatQ.one_mul, RatQ.neg_mul, RatQ.one_mul, RatQ.neg_neg, h2, RatQ.right_distrib, RatQ.one_mul]
      · have hi0b : (i % 2 == 0) = false := beq_false_of_ne hi0
        have hj0b : (j % 2 == 0) = true := beq_iff_eq.mpr hj0
        have hne : (i % 2 != j % 2) = true := by
          have hi1 : i % 2 = 1 := by omega
          simp [hi1, hj0]
        simp only [hi0b, hj0b, hne, Bool.false_eq_true, ↓reduceIte]
        have h1 : RatQ.ofInt 1 = RatQ.one := rfl
        have hm1 : RatQ.ofInt (-1) = RatQ.neg RatQ.one := (RatQ.ofInt_neg_eq 1).symm
        have h2 : RatQ.ofInt 2 = RatQ.add RatQ.one RatQ.one := (RatQ.ofInt_add_eq 1 1).symm
        rw [h1, hm1, RatQ.one_mul, RatQ.neg_mul, RatQ.one_mul, RatQ.neg_neg, h2, RatQ.right_distrib, RatQ.one_mul]
      · have hi0b : (i % 2 == 0) = false := beq_false_of_ne hi0
        have hj0b : (j % 2 == 0) = false := beq_false_of_ne hj0
        have hne : (i % 2 != j % 2) = false := by
          have hi1 : i % 2 = 1 := by omega
          have hj1 : j % 2 = 1 := by omega
          simp [hi1, hj1]
        simp only [hi0b, hj0b, hne, Bool.false_eq_true, ↓reduceIte]
        exact RatQ.add_neg _
    · have hcond : (decide (i / 2 < blocks.length) && j / 2 == i / 2) = false := by
        have hne : (j / 2 == i / 2) = false := beq_false_of_ne hblk
        simp [hne]
      simp only [hcond, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.add_neg _

/-- Exact evaluation of `<psi | M_A ⊗ M_B | psi>` for an anti-diagonal state `|psi> = sum_k v_k |k, 2m-k>`. -/
theorem antiDiag_expect_AB (m : Nat) (psiL : List Int) (MA MB : Nat → Nat → RatQ) :
    innerProd (2 * m + 1) (antiDiagPsi m psiL)
      (fun i j => finSum (2 * m + 1) (fun k => RatQ.mul (MA i k)
        (finSum (2 * m + 1) (fun l => RatQ.mul (MB j l) (antiDiagPsi m psiL k l))))) =
    finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
      RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
               (RatQ.mul (MA i k) (MB (2 * m - i) (2 * m - k))))) := by
  unfold innerProd
  apply finSum_congr; intro i hi
  have hrow :
      finSum (2 * m + 1) (fun j => RatQ.mul (antiDiagPsi m psiL i j)
        (finSum (2 * m + 1) (fun k => RatQ.mul (MA i k)
          (finSum (2 * m + 1) (fun l => RatQ.mul (MB j l) (antiDiagPsi m psiL k l)))))) =
      finSum (2 * m + 1) (fun j => if j == 2 * m - i then
        RatQ.mul (RatQ.ofInt (psiL.getD i 0))
          (finSum (2 * m + 1) (fun k => RatQ.mul (MA i k)
            (finSum (2 * m + 1) (fun l => RatQ.mul (MB j l) (antiDiagPsi m psiL k l)))))
        else RatQ.zero) := by
    apply finSum_congr; intro j _
    unfold antiDiagPsi
    by_cases h : j = 2 * m - i
    · have h1 : (i + j == 2 * m) = true := beq_iff_eq.mpr (by omega)
      have h2 : (j == 2 * m - i) = true := beq_iff_eq.mpr h
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (i + j == 2 * m) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * m - i) = false := beq_false_of_ne h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.zero_mul _
  rw [hrow, finSum_ite_eq (2 * m + 1) (2 * m - i) (by omega), finSum_mul_left]
  apply finSum_congr; intro k hk
  have hcol :
      finSum (2 * m + 1) (fun l => RatQ.mul (MB (2 * m - i) l) (antiDiagPsi m psiL k l)) =
      finSum (2 * m + 1) (fun l => if l == 2 * m - k then
        RatQ.mul (MB (2 * m - i) l) (RatQ.ofInt (psiL.getD k 0)) else RatQ.zero) := by
    apply finSum_congr; intro l _
    unfold antiDiagPsi
    by_cases h : l = 2 * m - k
    · have h1 : (k + l == 2 * m) = true := beq_iff_eq.mpr (by omega)
      have h2 : (l == 2 * m - k) = true := beq_iff_eq.mpr h
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (k + l == 2 * m) = false := beq_false_of_ne (by omega)
      have h2 : (l == 2 * m - k) = false := beq_false_of_ne h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.mul_zero _
  rw [hcol, finSum_ite_eq (2 * m + 1) (2 * m - k) (by omega)]
  rw [← RatQ.ofInt_mul_eq]
  -- Reorder products: pi * (MA * (MB * pk)) = (pi * pk) * (MA * MB)
  calc RatQ.mul (RatQ.ofInt (psiL.getD i 0))
         (RatQ.mul (MA i k) (RatQ.mul (MB (2 * m - i) (2 * m - k)) (RatQ.ofInt (psiL.getD k 0))))
      = RatQ.mul (RatQ.ofInt (psiL.getD i 0))
          (RatQ.mul (RatQ.ofInt (psiL.getD k 0)) (RatQ.mul (MA i k) (MB (2 * m - i) (2 * m - k)))) := by
            congr 1
            rw [← RatQ.mul_assoc, RatQ.mul_comm _ (RatQ.ofInt (psiL.getD k 0))]
  _ = RatQ.mul (RatQ.mul (RatQ.ofInt (psiL.getD i 0)) (RatQ.ofInt (psiL.getD k 0)))
        (RatQ.mul (MA i k) (MB (2 * m - i) (2 * m - k))) := (RatQ.mul_assoc _ _ _).symm

/-- Exact evaluation of `<psi | M_A ⊗ I | psi>` for an anti-diagonal state. -/
theorem antiDiag_expect_A (m : Nat) (psiL : List Int) (MA : Nat → Nat → RatQ) :
    innerProd (2 * m + 1) (antiDiagPsi m psiL)
      (fun i j => finSum (2 * m + 1) (fun k => RatQ.mul (MA i k) (antiDiagPsi m psiL k j))) =
    finSum (2 * m + 1) (fun i => RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD i 0)) (MA i i)) := by
  unfold innerProd
  apply finSum_congr; intro i hi
  have hrow :
      finSum (2 * m + 1) (fun j => RatQ.mul (antiDiagPsi m psiL i j)
        (finSum (2 * m + 1) (fun k => RatQ.mul (MA i k) (antiDiagPsi m psiL k j)))) =
      finSum (2 * m + 1) (fun j => if j == 2 * m - i then
        RatQ.mul (RatQ.ofInt (psiL.getD i 0))
          (finSum (2 * m + 1) (fun k => RatQ.mul (MA i k) (antiDiagPsi m psiL k j)))
        else RatQ.zero) := by
    apply finSum_congr; intro j _
    unfold antiDiagPsi
    by_cases h : j = 2 * m - i
    · have h1 : (i + j == 2 * m) = true := beq_iff_eq.mpr (by omega)
      have h2 : (j == 2 * m - i) = true := beq_iff_eq.mpr h
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (i + j == 2 * m) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * m - i) = false := beq_false_of_ne h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.zero_mul _
  rw [hrow, finSum_ite_eq (2 * m + 1) (2 * m - i) (by omega)]
  have hcol :
      finSum (2 * m + 1) (fun k => RatQ.mul (MA i k) (antiDiagPsi m psiL k (2 * m - i))) =
      finSum (2 * m + 1) (fun k => if k == i then RatQ.mul (MA i k) (RatQ.ofInt (psiL.getD k 0)) else RatQ.zero) := by
    apply finSum_congr; intro k _
    unfold antiDiagPsi
    by_cases h : k = i
    · have h1 : (k + (2 * m - i) == 2 * m) = true := beq_iff_eq.mpr (by omega)
      have h2 : (k == i) = true := beq_iff_eq.mpr h
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (k + (2 * m - i) == 2 * m) = false := beq_false_of_ne (by omega)
      have h2 : (k == i) = false := beq_false_of_ne h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.mul_zero _
  rw [hcol, finSum_ite_eq (2 * m + 1) i hi, ← RatQ.ofInt_mul_eq,
      RatQ.mul_comm (MA i i), ← RatQ.mul_assoc]

/-- Exact evaluation of `<psi | I ⊗ M_B | psi>` for an anti-diagonal state. -/
theorem antiDiag_expect_B (m : Nat) (psiL : List Int) (MB : Nat → Nat → RatQ) :
    innerProd (2 * m + 1) (antiDiagPsi m psiL)
      (fun i j => finSum (2 * m + 1) (fun l => RatQ.mul (MB j l) (antiDiagPsi m psiL i l))) =
    finSum (2 * m + 1) (fun i =>
      RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD i 0)) (MB (2 * m - i) (2 * m - i))) := by
  unfold innerProd
  apply finSum_congr; intro i hi
  have hrow :
      finSum (2 * m + 1) (fun j => RatQ.mul (antiDiagPsi m psiL i j)
        (finSum (2 * m + 1) (fun l => RatQ.mul (MB j l) (antiDiagPsi m psiL i l)))) =
      finSum (2 * m + 1) (fun j => if j == 2 * m - i then
        RatQ.mul (RatQ.ofInt (psiL.getD i 0))
          (finSum (2 * m + 1) (fun l => RatQ.mul (MB j l) (antiDiagPsi m psiL i l)))
        else RatQ.zero) := by
    apply finSum_congr; intro j _
    unfold antiDiagPsi
    by_cases h : j = 2 * m - i
    · have h1 : (i + j == 2 * m) = true := beq_iff_eq.mpr (by omega)
      have h2 : (j == 2 * m - i) = true := beq_iff_eq.mpr h
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (i + j == 2 * m) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * m - i) = false := beq_false_of_ne h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.zero_mul _
  rw [hrow, finSum_ite_eq (2 * m + 1) (2 * m - i) (by omega)]
  have hcol :
      finSum (2 * m + 1) (fun l => RatQ.mul (MB (2 * m - i) l) (antiDiagPsi m psiL i l)) =
      finSum (2 * m + 1) (fun l => if l == 2 * m - i then
        RatQ.mul (MB (2 * m - i) l) (RatQ.ofInt (psiL.getD i 0)) else RatQ.zero) := by
    apply finSum_congr; intro l _
    unfold antiDiagPsi
    by_cases h : l = 2 * m - i
    · have h1 : (i + l == 2 * m) = true := beq_iff_eq.mpr (by omega)
      have h2 : (l == 2 * m - i) = true := beq_iff_eq.mpr h
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (i + l == 2 * m) = false := beq_false_of_ne (by omega)
      have h2 : (l == 2 * m - i) = false := beq_false_of_ne h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact RatQ.mul_zero _
  rw [hcol, finSum_ite_eq (2 * m + 1) (2 * m - i) (by omega), ← RatQ.ofInt_mul_eq,
      RatQ.mul_comm (MB (2 * m - i) (2 * m - i)), ← RatQ.mul_assoc]

/-- Exact tridiagonal identity for `blockChainStrategy`:
    `normDen * (evalI3322Scaled4 + 4)` equals the exact diagonal + off-diagonal sums! -/
theorem blockChain_eval_tridiag (blocks : List (Int × Int × Bool)) (psiL : List Int)
    (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
    (hlen : psiL.length = 2 * blocks.length + 1)
    (hpos : 0 < sumSq psiL 0) :
    let S := blockChainStrategy blocks psiL hvalid hlen hpos
    let m := blocks.length
    RatQ.mul (RatQ.ofInt S.normDen)
      (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4)) =
    RatQ.add
      (finSum (2 * m + 1) (fun k =>
        RatQ.mul (RatQ.neg (RatQ.add (sDiagRat blocks k)
                   (RatQ.add (sDiagRat blocks (2 * m - k))
                             (RatQ.mul (sDiagRat blocks k) (sDiagRat blocks (2 * m - k))))))
                 (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0))))
      (finSum m (fun j =>
        RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blocks j))
                 (RatQ.ofInt (psiL.getD (2 * j) 0 * psiL.getD (2 * j + 1) 0 +
                              psiL.getD (2 * m - 2 * j) 0 * psiL.getD (2 * m - 2 * j - 1) 0)))) := by
  intro S m
  -- Step 1: Expand evalI3322Scaled4 + 4 and multiply through by normDen to clear invPos!
  have hclear : ∀ w : NcWord,
      RatQ.mul (RatQ.ofInt S.normDen) (S.mu w) = innerProd (2 * m + 1) S.psi (S.applyWord w S.psi) := by
    intro w
    unfold FiniteQuantumStrategy.mu
    rw [RatQ.mul_comm (RatQ.ofInt S.normDen), RatQ.mul_assoc, RatQ.mul_comm (RatQ.invPos _ _),
        RatQ.mul_invPos_cancel, RatQ.mul_one]
  -- Simplify evalI3322Scaled4 + 4 directly into the 12 non-identity terms
  have hexp4 :
      RatQ.mul (RatQ.ofInt S.normDen)
        (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4)) =
      RatQ.add
        (RatQ.neg (RatQ.add (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a0] S.psi))
                                      (innerProd (2 * m + 1) S.psi (S.applyWord [.a1] S.psi)))
                            (RatQ.add (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.b0] S.psi))
                                                (innerProd (2 * m + 1) S.psi (S.applyWord [.b1] S.psi)))
                                      (RatQ.add (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b0] S.psi))
                                                          (innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b1] S.psi)))
                                                (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b0] S.psi))
                                                          (innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b1] S.psi)))))))
        (RatQ.add
          (RatQ.neg (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b2] S.psi))
                              (RatQ.neg (innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b2] S.psi)))))
          (RatQ.neg (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a2, .b0] S.psi))
                              (RatQ.neg (innerProd (2 * m + 1) S.psi (S.applyWord [.a2, .b1] S.psi)))))) := by
    unfold evalI3322Scaled4 i3322Scaled4Terms
    simp only [List.map_cons, List.map_nil, OrderedCommRing.sumList, rr_zero, rr_add, rr_mul, RatQ.add_zero]
    simp only [FiniteQuantumStrategy.toQuantumState, S.mu_id, RatQ.ofInt_eq, RatQ.mul_one]
    -- Use ring arithmetic on the 13 terms
    have hcancel : ∀ x, RatQ.add (RatQ.add (RatQ.ofInt (-4)) x) (RatQ.ofInt 4) = x := by
      intro x
      rw [RatQ.add_comm (RatQ.ofInt (-4)) x, RatQ.add_assoc]
      have h0 : RatQ.add (RatQ.ofInt (-4)) (RatQ.ofInt 4) = RatQ.zero := by
        rw [RatQ.ofInt_add_eq]; rfl
      rw [h0, RatQ.add_zero]
    rw [hcancel]
    have hm1 : ∀ x, RatQ.mul (RatQ.ofInt (-1)) x = RatQ.neg x := by
      intro x
      have h : RatQ.ofInt (-1) = RatQ.neg RatQ.one := (RatQ.ofInt_neg_eq 1).symm
      rw [h, RatQ.neg_mul, RatQ.one_mul]
    have hp1 : ∀ x, RatQ.mul (RatQ.ofInt 1) x = x := RatQ.one_mul
    simp only [hm1, hp1]
    -- Distribute normDen over all 12 terms and apply hclear
    repeat rw [RatQ.left_distrib]
    repeat rw [RatQ.mul_neg]
    simp only [hclear]
    -- Explicit 12-term re-association (instant, zero AC search!)
    have hreassoc : ∀ (a0 a1 b0 b1 c00 c01 c02 c10 c11 c12 c20 c21 : RatQ),
        RatQ.add (RatQ.neg a0) (RatQ.add (RatQ.neg a1) (RatQ.add (RatQ.neg b0) (RatQ.add (RatQ.neg b1)
          (RatQ.add (RatQ.neg c00) (RatQ.add (RatQ.neg c01) (RatQ.add (RatQ.neg c02)
            (RatQ.add (RatQ.neg c10) (RatQ.add (RatQ.neg c11) (RatQ.add c12
              (RatQ.add (RatQ.neg c20) c21)))))))))) =
        RatQ.add
          (RatQ.neg (RatQ.add (RatQ.add a0 a1)
            (RatQ.add (RatQ.add b0 b1) (RatQ.add (RatQ.add c00 c01) (RatQ.add c10 c11)))))
          (RatQ.add (RatQ.neg (RatQ.add c02 (RatQ.neg c12)))
                    (RatQ.neg (RatQ.add c20 (RatQ.neg c21)))) := by
      intro a0 a1 b0 b1 c00 c01 c02 c10 c11 c12 c20 c21
      repeat rw [RatQ.neg_add_distrib]
      repeat rw [RatQ.neg_neg]
      repeat rw [RatQ.add_assoc]
      -- Swap only c02 past (c10, c11) to bring c02 next to c12!
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      rw [RatQ.add_left_comm (RatQ.neg c02) (RatQ.neg c10)]
      congr 1
      rw [RatQ.add_left_comm (RatQ.neg c02) (RatQ.neg c11)]
    exact hreassoc _ _ _ _ _ _ _ _ _ _ _ _
  rw [hexp4]
  -- Step 2: Evaluate the diagonal group using antiDiag_expect_A, antiDiag_expect_B, antiDiag_expect_AB!
  have hdiag :
      RatQ.neg (RatQ.add (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a0] S.psi))
                                   (innerProd (2 * m + 1) S.psi (S.applyWord [.a1] S.psi)))
                         (RatQ.add (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.b0] S.psi))
                                             (innerProd (2 * m + 1) S.psi (S.applyWord [.b1] S.psi)))
                                   (RatQ.add (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b0] S.psi))
                                                       (innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b1] S.psi)))
                                             (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b0] S.psi))
                                                       (innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b1] S.psi)))))) =
      finSum (2 * m + 1) (fun k =>
        RatQ.mul (RatQ.neg (RatQ.add (sDiagRat blocks k)
                   (RatQ.add (sDiagRat blocks (2 * m - k))
                             (RatQ.mul (sDiagRat blocks k) (sDiagRat blocks (2 * m - k))))))
                 (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0))) := by
    have hA0 : innerProd (2 * m + 1) S.psi (S.applyWord [.a0] S.psi) =
               finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks 1 k k)) :=
      antiDiag_expect_A m psiL (blockMat blocks 1)
    have hA1 : innerProd (2 * m + 1) S.psi (S.applyWord [.a1] S.psi) =
               finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks (-1) k k)) :=
      antiDiag_expect_A m psiL (blockMat blocks (-1))
    have hB0 : innerProd (2 * m + 1) S.psi (S.applyWord [.b0] S.psi) =
               finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks 1 (2 * m - k) (2 * m - k))) :=
      antiDiag_expect_B m psiL (blockMat blocks 1)
    have hB1 : innerProd (2 * m + 1) S.psi (S.applyWord [.b1] S.psi) =
               finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks (-1) (2 * m - k) (2 * m - k))) :=
      antiDiag_expect_B m psiL (blockMat blocks (-1))
    have hA0B0 : innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b0] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (blockMat blocks 1 i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL (blockMat blocks 1) (blockMat blocks 1)
    have hA0B1 : innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b1] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (blockMat blocks 1 i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL (blockMat blocks 1) (blockMat blocks (-1))
    have hA1B0 : innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b0] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (blockMat blocks (-1) i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL (blockMat blocks (-1)) (blockMat blocks 1)
    have hA1B1 : innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b1] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (blockMat blocks (-1) i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL (blockMat blocks (-1)) (blockMat blocks (-1))
    rw [hA0, hA1, hB0, hB1, hA0B0, hA0B1, hA1B0, hA1B1]
    -- Combine A0+A1, B0+B1, and (A0+A1)(B0+B1)
    have hSA :
        RatQ.add (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks 1 k k)))
                 (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks (-1) k k))) =
        finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (sDiagRat blocks k)) := by
      rw [← finSum_add]
      apply finSum_congr; intro k hk
      rw [← RatQ.left_distrib, blockMat_add_eq_sDiag blocks k k hk]
      simp
    have hSB :
        RatQ.add (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks 1 (2 * m - k) (2 * m - k))))
                 (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (blockMat blocks (-1) (2 * m - k) (2 * m - k)))) =
        finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)) (sDiagRat blocks (2 * m - k))) := by
      rw [← finSum_add]
      apply finSum_congr; intro k hk
      rw [← RatQ.left_distrib, blockMat_add_eq_sDiag blocks (2 * m - k) (2 * m - k) (by omega)]
      simp
    have hSASB :
        RatQ.add
          (RatQ.add
            (finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
              RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                       (RatQ.mul (blockMat blocks 1 i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))))
            (finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
              RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                       (RatQ.mul (blockMat blocks 1 i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k)))))))
          (RatQ.add
            (finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
              RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                       (RatQ.mul (blockMat blocks (-1) i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))))
            (finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
              RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                       (RatQ.mul (blockMat blocks (-1) i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k))))))) =
        finSum (2 * m + 1) (fun i =>
          RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD i 0))
                   (RatQ.mul (sDiagRat blocks i) (sDiagRat blocks (2 * m - i)))) := by
      rw [← finSum_add, ← finSum_add, ← finSum_add]
      apply finSum_congr; intro i hi
      rw [← finSum_add, ← finSum_add, ← finSum_add]
      have hinner :
          finSum (2 * m + 1) (fun k =>
            RatQ.add
              (RatQ.add
                (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                          (RatQ.mul (blockMat blocks 1 i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))
                (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                          (RatQ.mul (blockMat blocks 1 i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k)))))
              (RatQ.add
                (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                          (RatQ.mul (blockMat blocks (-1) i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))
                (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                          (RatQ.mul (blockMat blocks (-1) i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k)))))) =
          finSum (2 * m + 1) (fun k => if i == k then
            RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                     (RatQ.mul (sDiagRat blocks i) (sDiagRat blocks (2 * m - i)))
            else RatQ.zero) := by
        apply finSum_congr; intro k hk
        rw [← RatQ.left_distrib, ← RatQ.left_distrib, ← RatQ.left_distrib,
            ← RatQ.left_distrib, ← RatQ.left_distrib, ← RatQ.right_distrib,
            blockMat_add_eq_sDiag blocks i k hi,
            blockMat_add_eq_sDiag blocks (2 * m - i) (2 * m - k) (by omega)]
        by_cases hik : i = k
        · subst hik; simp
        · have h1 : (i == k) = false := beq_false_of_ne hik
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.zero_mul, RatQ.mul_zero]
      rw [hinner, finSum_ite_eq_rev (2 * m + 1) i hi]
    rw [hSA, hSB, hSASB, ← finSum_add, ← finSum_add, finSum_neg]
    apply finSum_congr; intro k _
    rw [← RatQ.left_distrib, ← RatQ.left_distrib, RatQ.mul_comm, RatQ.neg_mul]
  -- Step 3: Evaluate the off-diagonal groups -(D_A ⊗ B_2) and -(A_2 ⊗ D_B)!
  have hoff1 :
      RatQ.neg (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b2] S.psi))
                         (RatQ.neg (innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b2] S.psi)))) =
      finSum m (fun j =>
        RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blocks j))
                 (RatQ.ofInt (psiL.getD (2 * j) 0 * psiL.getD (2 * j + 1) 0))) := by
    have hA0B2 : innerProd (2 * m + 1) S.psi (S.applyWord [.a0, .b2] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL (blockMat blocks 1) swapMat
    have hA1B2 : innerProd (2 * m + 1) S.psi (S.applyWord [.a1, .b2] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL (blockMat blocks (-1)) swapMat
    rw [hA0B2, hA1B2, finSum_neg, ← finSum_add, finSum_neg]
    have hcombine :
        finSum (2 * m + 1) (fun i => RatQ.neg (RatQ.add
          (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
            (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k)))))
          (RatQ.neg (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
            (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k)))))))) =
        finSum (2 * m + 1) (fun i =>
          if i < 2 * m then
            let partner := if i % 2 == 0 then i + 1 else i - 1
            RatQ.mul (RatQ.mul (RatQ.ofInt (-2)) (blkS blocks (i / 2)))
                     (RatQ.ofInt (psiL.getD i 0 * psiL.getD partner 0))
          else RatQ.zero) := by
      apply finSum_congr; intro i hi
      rw [finSum_neg, ← finSum_add, finSum_neg]
      by_cases him : i < 2 * m
      · simp only [him, ↓reduceIte]
        let partner := if i % 2 == 0 then i + 1 else i - 1
        have hp_lt : partner < 2 * m + 1 := by dsimp [partner]; split <;> omega
        have hpick :
            finSum (2 * m + 1) (fun k => RatQ.neg (RatQ.add
              (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k))))
              (RatQ.neg (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k))))))) =
            finSum (2 * m + 1) (fun k => if k == partner then
              RatQ.mul (RatQ.mul (RatQ.ofInt (-2)) (blkS blocks (i / 2)))
                       (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
              else RatQ.zero) := by
          apply finSum_congr; intro k hk
          rw [← RatQ.mul_neg, ← RatQ.left_distrib, ← RatQ.neg_mul (blockMat blocks (-1) i k),
              ← RatQ.right_distrib, blockMat_sub_eq_diff blocks i k hi]
          by_cases hkp : k = partner
          · subst hkp
            have hcond : (i / 2 < blocks.length && partner / 2 == i / 2 && (i % 2 != partner % 2)) = true := by
              dsimp [partner]
              by_cases he : (i % 2 == 0) = true
              · have he0 : i % 2 = 0 := beq_iff_eq.mp he
                simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
                omega
              · have ho1 : i % 2 = 1 := by
                  have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr he); omega
                simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
                omega
            have hswap : swapMat (2 * m - i) (2 * m - partner) = RatQ.one := by
              unfold swapMat swap2
              dsimp [partner]
              by_cases he : (i % 2 == 0) = true
              · have he0 : i % 2 = 0 := beq_iff_eq.mp he
                have hne0 : (2 * m - i == 0) = false := beq_false_of_ne (by omega)
                have hev : ((2 * m - i) % 2 == 1) = false := beq_false_of_ne (by omega)
                have heq : (2 * m - (i + 1) == 2 * m - i - 1) = true := beq_iff_eq.mpr (by omega)
                simp only [he, ↓reduceIte, hne0, hev, Bool.false_eq_true, heq]
              · have ho1 : i % 2 = 1 := by
                  have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr he); omega
                have hne0 : (2 * m - i == 0) = false := beq_false_of_ne (by omega)
                have hod : ((2 * m - i) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
                have heq : (2 * m - (i - 1) == 2 * m - i + 1) = true := beq_iff_eq.mpr (by omega)
                simp only [he, Bool.false_eq_true, ↓reduceIte, hne0, hod, heq]
            simp only [beq_self_eq_true, ↓reduceIte, hcond, hswap, RatQ.mul_one]
            rw [RatQ.mul_comm, ← RatQ.neg_mul, ← RatQ.neg_mul, ← RatQ.ofInt_neg_eq]
          · have hkb : (k == partner) = false := beq_false_of_ne hkp
            have hcond : (i / 2 < blocks.length && k / 2 == i / 2 && (i % 2 != k % 2)) = false := by
              cases hc : (i / 2 < blocks.length && k / 2 == i / 2 && (i % 2 != k % 2)) with
              | false => rfl
              | true =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
                  exfalso
                  apply hkp
                  dsimp [partner]
                  by_cases he : (i % 2 == 0) = true
                  · have he0 : i % 2 = 0 := beq_iff_eq.mp he
                    simp only [he, ↓reduceIte]; omega
                  · have ho1 : i % 2 = 1 := by
                      have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr he); omega
                    simp only [he, Bool.false_eq_true, ↓reduceIte]; omega
            simp only [hkb, hcond, Bool.false_eq_true, ↓reduceIte]
            rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.neg_zero]
        rw [hpick, finSum_ite_eq (2 * m + 1) partner hp_lt]
      · simp only [him, ↓reduceIte]
        have hz : finSum (2 * m + 1) (fun k => RatQ.neg (RatQ.add
                    (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                      (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k))))
                    (RatQ.neg (RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                      (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k))))))) =
                  finSum (2 * m + 1) (fun _ => RatQ.zero) := by
          apply finSum_congr; intro k _
          rw [← RatQ.mul_neg, ← RatQ.left_distrib, ← RatQ.neg_mul (blockMat blocks (-1) i k),
              ← RatQ.right_distrib, blockMat_sub_eq_diff blocks i k hi]
          have hlt : decide (i / 2 < blocks.length) = false := decide_eq_false (by omega)
          simp only [hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.neg_zero]
        rw [hz, finSum_zero]
    rw [hcombine, finSum_two_mul_succ]
    have hnot : ¬(2 * m < 2 * m) := by omega
    simp only [hnot, ↓reduceIte, RatQ.add_zero]
    apply finSum_congr; intro j hj
    have h2j : 2 * j < 2 * m := by omega
    have h2j1 : 2 * j + 1 < 2 * m := by omega
    have he2j : (2 * j % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    have ho2j1 : ((2 * j + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hd1 : 2 * j / 2 = j := by omega
    have hd2 : (2 * j + 1) / 2 = j := by omega
    have hsub : 2 * j + 1 - 1 = 2 * j := by omega
    simp only [h2j, h2j1, he2j, ho2j1, Bool.false_eq_true, ↓reduceIte, hd1, hd2, hsub]
    rw [Int.mul_comm (psiL.getD (2 * j + 1) 0) (psiL.getD (2 * j) 0)]
    rw [← RatQ.right_distrib, ← RatQ.right_distrib, RatQ.ofInt_add_eq]
    rfl
  -- Step 4: Evaluate -(A_2 ⊗ D_B) by the exact same pairing (via index reversal i' = 2*m - i)!
  have hoff2 :
      RatQ.neg (RatQ.add (innerProd (2 * m + 1) S.psi (S.applyWord [.a2, .b0] S.psi))
                         (RatQ.neg (innerProd (2 * m + 1) S.psi (S.applyWord [.a2, .b1] S.psi)))) =
      finSum m (fun j =>
        RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blocks j))
                 (RatQ.ofInt (psiL.getD (2 * m - 2 * j) 0 * psiL.getD (2 * m - 2 * j - 1) 0))) := by
    have hA2B0 : innerProd (2 * m + 1) S.psi (S.applyWord [.a2, .b0] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (swapMat i k) (blockMat blocks 1 (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL swapMat (blockMat blocks 1)
    have hA2B1 : innerProd (2 * m + 1) S.psi (S.applyWord [.a2, .b1] S.psi) =
                 finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
                   RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                            (RatQ.mul (swapMat i k) (blockMat blocks (-1) (2 * m - i) (2 * m - k))))) :=
      antiDiag_expect_AB m psiL swapMat (blockMat blocks (-1))
    rw [hA2B0, hA2B1]
    -- Reverse outer and inner sum indices (i -> 2*m - i, k -> 2*m - k) so it matches hoff1 verbatim!
    have hrevSum : ∀ (f : Nat → RatQ), finSum (2 * m + 1) f = finSum (2 * m + 1) (fun i => f (2 * m - i)) := by
      intro f
      have hgen : ∀ (n : Nat) (g : Nat → RatQ),
          finSum n g = RatQ.ratRing.sumList ((List.range n).reverse.map g) := by
        intro n g
        unfold finSum
        have hrevList : ∀ (xs : List Nat),
            RatQ.ratRing.sumList (xs.map g) = RatQ.ratRing.sumList (xs.reverse.map g) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons a as iha =>
              simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
                         OrderedCommRing.sumList, RatQ.ratRing.sumList_append, rr_add, rr_zero, RatQ.add_zero]
              rw [iha, RatQ.add_comm]
        exact hrevList (List.range n)
      rw [hgen (2 * m + 1) f]
      have hrangeRev : ∀ k : Nat, (List.range k).reverse = (List.range k).map (fun i => k - 1 - i) := by
        intro k
        induction k with
        | zero => rfl
        | succ t iht =>
            conv => lhs; rw [List.range_succ, List.reverse_append, iht]
            conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
                       Nat.add_sub_cancel, Nat.sub_zero]
            congr 1
            apply List.map_congr_left
            intro x _
            change t - 1 - x = t - (x + 1)
            omega
      rw [hrangeRev (2 * m + 1), List.map_map]
      unfold finSum
      apply RatQ.ratRing.sumList_congr
      intro i _
      simp only [Function.comp_apply, Nat.add_sub_cancel]
    have hrev2 : ∀ (M : Nat → Nat → RatQ),
        finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
          RatQ.mul (RatQ.ofInt (psiL.getD i 0 * psiL.getD k 0))
                   (RatQ.mul (swapMat i k) (M (2 * m - i) (2 * m - k))))) =
        finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun k =>
          RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
                   (RatQ.mul (M i k) (swapMat (2 * m - i) (2 * m - k))))) := by
      intro M
      rw [hrevSum]
      apply finSum_congr; intro i hi
      rw [hrevSum]
      apply finSum_congr; intro k hk
      have hi2 : 2 * m - (2 * m - i) = i := by omega
      have hk2 : 2 * m - (2 * m - k) = k := by omega
      rw [hi2, hk2, RatQ.mul_comm (swapMat (2 * m - i) (2 * m - k))]
    rw [hrev2 (blockMat blocks 1), hrev2 (blockMat blocks (-1))]
    rw [finSum_neg, ← finSum_add, finSum_neg]
    have hcombine :
        finSum (2 * m + 1) (fun i => RatQ.neg (RatQ.add
          (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
            (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k)))))
          (RatQ.neg (finSum (2 * m + 1) (fun k => RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
            (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k)))))))) =
        finSum (2 * m + 1) (fun i =>
          if i < 2 * m then
            let partner := if i % 2 == 0 then i + 1 else i - 1
            RatQ.mul (RatQ.mul (RatQ.ofInt (-2)) (blkS blocks (i / 2)))
                     (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - partner) 0))
          else RatQ.zero) := by
      apply finSum_congr; intro i hi
      rw [finSum_neg, ← finSum_add, finSum_neg]
      by_cases him : i < 2 * m
      · simp only [him, ↓reduceIte]
        let partner := if i % 2 == 0 then i + 1 else i - 1
        have hp_lt : partner < 2 * m + 1 := by dsimp [partner]; split <;> omega
        have hpick :
            finSum (2 * m + 1) (fun k => RatQ.neg (RatQ.add
              (RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
                (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k))))
              (RatQ.neg (RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
                (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k))))))) =
            finSum (2 * m + 1) (fun k => if k == partner then
              RatQ.mul (RatQ.mul (RatQ.ofInt (-2)) (blkS blocks (i / 2)))
                       (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
              else RatQ.zero) := by
          apply finSum_congr; intro k hk
          rw [← RatQ.mul_neg, ← RatQ.left_distrib, ← RatQ.neg_mul (blockMat blocks (-1) i k),
              ← RatQ.right_distrib, blockMat_sub_eq_diff blocks i k hi]
          by_cases hkp : k = partner
          · subst hkp
            have hcond : (i / 2 < blocks.length && partner / 2 == i / 2 && (i % 2 != partner % 2)) = true := by
              dsimp [partner]
              by_cases he : (i % 2 == 0) = true
              · have he0 : i % 2 = 0 := beq_iff_eq.mp he
                simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
                omega
              · have ho1 : i % 2 = 1 := by
                  have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr he); omega
                simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
                omega
            have hswap : swapMat (2 * m - i) (2 * m - partner) = RatQ.one := by
              unfold swapMat swap2
              dsimp [partner]
              by_cases he : (i % 2 == 0) = true
              · have he0 : i % 2 = 0 := beq_iff_eq.mp he
                have hne0 : (2 * m - i == 0) = false := beq_false_of_ne (by omega)
                have hev : ((2 * m - i) % 2 == 1) = false := beq_false_of_ne (by omega)
                have heq : (2 * m - (i + 1) == 2 * m - i - 1) = true := beq_iff_eq.mpr (by omega)
                simp only [he, ↓reduceIte, hne0, hev, Bool.false_eq_true, heq]
              · have ho1 : i % 2 = 1 := by
                  have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr he); omega
                have hne0 : (2 * m - i == 0) = false := beq_false_of_ne (by omega)
                have hod : ((2 * m - i) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
                have heq : (2 * m - (i - 1) == 2 * m - i + 1) = true := beq_iff_eq.mpr (by omega)
                simp only [he, Bool.false_eq_true, ↓reduceIte, hne0, hod, heq]
            simp only [beq_self_eq_true, ↓reduceIte, hcond, hswap, RatQ.mul_one]
            rw [RatQ.mul_comm, ← RatQ.neg_mul, ← RatQ.neg_mul, ← RatQ.ofInt_neg_eq]
          · have hkb : (k == partner) = false := beq_false_of_ne hkp
            have hcond : (i / 2 < blocks.length && k / 2 == i / 2 && (i % 2 != k % 2)) = false := by
              cases hc : (i / 2 < blocks.length && k / 2 == i / 2 && (i % 2 != k % 2)) with
              | false => rfl
              | true =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
                  exfalso
                  apply hkp
                  dsimp [partner]
                  by_cases he : (i % 2 == 0) = true
                  · have he0 : i % 2 = 0 := beq_iff_eq.mp he
                    simp only [he, ↓reduceIte]; omega
                  · have ho1 : i % 2 = 1 := by
                      have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr he); omega
                    simp only [he, Bool.false_eq_true, ↓reduceIte]; omega
            simp only [hkb, hcond, Bool.false_eq_true, ↓reduceIte]
            rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.neg_zero]
        rw [hpick, finSum_ite_eq (2 * m + 1) partner hp_lt]
      · simp only [him, ↓reduceIte]
        have hz : finSum (2 * m + 1) (fun k => RatQ.neg (RatQ.add
                    (RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
                      (RatQ.mul (blockMat blocks 1 i k) (swapMat (2 * m - i) (2 * m - k))))
                    (RatQ.neg (RatQ.mul (RatQ.ofInt (psiL.getD (2 * m - i) 0 * psiL.getD (2 * m - k) 0))
                      (RatQ.mul (blockMat blocks (-1) i k) (swapMat (2 * m - i) (2 * m - k))))))) =
                  finSum (2 * m + 1) (fun _ => RatQ.zero) := by
          apply finSum_congr; intro k _
          rw [← RatQ.mul_neg, ← RatQ.left_distrib, ← RatQ.neg_mul (blockMat blocks (-1) i k),
              ← RatQ.right_distrib, blockMat_sub_eq_diff blocks i k hi]
          have hlt : decide (i / 2 < blocks.length) = false := decide_eq_false (by omega)
          simp only [hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.neg_zero]
        rw [hz, finSum_zero]
    rw [hcombine, finSum_two_mul_succ]
    have hnot : ¬(2 * m < 2 * m) := by omega
    simp only [hnot, ↓reduceIte, RatQ.add_zero]
    apply finSum_congr; intro j hj
    have h2j : 2 * j < 2 * m := by omega
    have h2j1 : 2 * j + 1 < 2 * m := by omega
    have he2j : (2 * j % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    have ho2j1 : ((2 * j + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hd1 : 2 * j / 2 = j := by omega
    have hd2 : (2 * j + 1) / 2 = j := by omega
    have hsub1 : 2 * j + 1 - 1 = 2 * j := by omega
    have hsub2 : 2 * m - (2 * j + 1) = 2 * m - 2 * j - 1 := by omega
    simp only [h2j, h2j1, he2j, ho2j1, Bool.false_eq_true, ↓reduceIte, hd1, hd2, hsub1, hsub2]
    rw [Int.mul_comm (psiL.getD (2 * m - 2 * j - 1) 0) (psiL.getD (2 * m - 2 * j) 0)]
    rw [← RatQ.right_distrib, ← RatQ.right_distrib, RatQ.ofInt_add_eq]
    rfl
  rw [hdiag, hoff1, hoff2, ← finSum_add]
  congr 1
  apply finSum_congr; intro j _
  rw [← RatQ.left_distrib, RatQ.ofInt_add_eq]

/-! ### Soundness of Pure-Kernel `checkDiagAux`, `checkOffAux`, and `checkLowerBound` -/

theorem buildSDiag_length (blocks : List (Int × Int × Bool)) :
    (buildSDiag blocks).length = 2 * blocks.length + 1 := by
  induction blocks with
  | nil => rfl
  | cons _ rest ih =>
      simp only [buildSDiag, List.length_cons, ih]
      omega

theorem buildSDiag_getD (blocks : List (Int × Int × Bool)) (k : Nat) (hk : k < 2 * blocks.length + 1) :
    let (n, d) := (buildSDiag blocks).getD k (0, 1)
    safeRat n d = sDiagRat blocks k := by
  induction blocks generalizing k with
  | nil =>
      simp only [List.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      unfold buildSDiag sDiagRat safeRat
      simp only [List.length_nil, Nat.mul_zero, beq_self_eq_true, ↓reduceIte, List.getD_cons_zero]
      have hpos : (0 : Int) < 1 := by omega
      simp only [hpos, ↓reduceDIte]
      rfl
  | cons b rest ih =>
      cases k with
      | zero =>
          unfold buildSDiag sDiagRat blkC safeRat
          simp only [List.length_cons, List.getD_cons_zero, Nat.zero_mod, Nat.zero_div,
                     beq_self_eq_true, ↓reduceIte]
          have hne : (0 == 2 * (rest.length + 1)) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases hd : 0 < blkDn b
          · simp only [hd, ↓reduceDIte]
            change RatQ.mk (2 * blkCn b) (blkDn b) hd =
                   RatQ.mul (RatQ.mk 2 1 (by omega)) (RatQ.mk (blkCn b) (blkDn b) hd)
            rw [RatQ.mk_mul_mk]
            apply RatQ.mk_eq_mk
            rw [Int.one_mul]
          · simp only [hd, ↓reduceDIte]
            exact (RatQ.mul_zero _).symm
      | succ k1 =>
          cases k1 with
          | zero =>
              unfold buildSDiag sDiagRat blkC safeRat
              have h1m : (1 % 2 == 0) = false := rfl
              have h1d : 1 / 2 = 0 := rfl
              have hne : (1 == 2 * (rest.length + 1)) = false := beq_false_of_ne (by omega)
              simp only [List.length_cons, List.getD_cons_succ, List.getD_cons_zero,
                         hne, h1m, h1d, Bool.false_eq_true, ↓reduceIte]
              by_cases hd : 0 < blkDn b
              · simp only [hd, ↓reduceDIte]
                change RatQ.mk (-(2 * blkCn b)) (blkDn b) hd =
                       RatQ.mul (RatQ.mk (-2) 1 (by omega)) (RatQ.mk (blkCn b) (blkDn b) hd)
                rw [RatQ.mk_mul_mk]
                apply RatQ.mk_eq_mk
                have h2n : -(2 * blkCn b) = (-2) * blkCn b := (Int.neg_mul 2 (blkCn b)).symm
                rw [Int.one_mul, h2n]
              · simp only [hd, ↓reduceDIte]
                exact (RatQ.mul_zero _).symm
          | succ k2 =>
              have hk2 : k2 < 2 * rest.length + 1 := by simp only [List.length_cons] at hk; omega
              have hrec := ih k2 hk2
              simp only [buildSDiag, List.getD_cons_succ] at hrec ⊢
              rw [hrec]
              unfold sDiagRat blkC
              simp only [List.length_cons]
              have h1 : (k2 + 1 + 1 == 2 * (rest.length + 1)) = (k2 == 2 * rest.length) := by
                by_cases h : k2 = 2 * rest.length
                · subst h
                  have he : 2 * rest.length + 1 + 1 = 2 * (rest.length + 1) := by omega
                  rw [he, beq_self_eq_true, beq_self_eq_true]
                · have ha : (k2 + 1 + 1 == 2 * (rest.length + 1)) = false := beq_false_of_ne (by omega)
                  have hb : (k2 == 2 * rest.length) = false := beq_false_of_ne h
                  rw [ha, hb]
              have h2 : ((k2 + 1 + 1) % 2 == 0) = (k2 % 2 == 0) := by
                have hm : (k2 + 1 + 1) % 2 = k2 % 2 := by omega
                rw [hm]
              have h3 : (k2 + 1 + 1) / 2 = k2 / 2 + 1 := by omega
              rw [h1, h2, h3]
              simp only [List.getD_cons_succ]

theorem checkDiagAux_sound (xs ys : List (Int × Int)) (ps qs : List Int) (acc sumOut : Int)
    (h : checkDiagAux xs ys ps qs acc = (true, sumOut)) :
    RatQ.le (RatQ.ofInt (sumOut - acc))
      (finSum xs.length (fun i =>
        let (na, da) := xs.getD i (0, 1)
        let (nb, db) := ys.getD i (0, 1)
        let pk := ps.getD i 0
        RatQ.mul (RatQ.ofInt lowerScaleS)
          (RatQ.mul (RatQ.neg (RatQ.add (safeRat na da)
                     (RatQ.add (safeRat nb db) (RatQ.mul (safeRat na da) (safeRat nb db)))))
                    (RatQ.ofInt (pk * pk))))) := by
  induction xs generalizing ys ps qs acc with
  | nil =>
      cases ys with
      | cons _ _ => simp [checkDiagAux] at h
      | nil =>
          cases ps with
          | cons _ _ => simp [checkDiagAux] at h
          | nil =>
              cases qs with
              | cons _ _ => simp [checkDiagAux] at h
              | nil =>
                  simp only [checkDiagAux, Prod.mk.injEq] at h
                  have hsub : sumOut - acc = 0 := by omega
                  rw [hsub]
                  exact RatQ.le_refl _
  | cons a r1 ih =>
      cases ys with
      | nil => simp [checkDiagAux] at h
      | cons b r2 =>
          cases ps with
          | nil => simp [checkDiagAux] at h
          | cons pk r3 =>
              cases qs with
              | nil => simp [checkDiagAux] at h
              | cons qk r4 =>
                  rcases a with ⟨na, da⟩
                  rcases b with ⟨nb, db⟩
                  unfold checkDiagAux at h
                  dsimp only at h
                  split at h
                  · rename_i hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨hda, hdb⟩, hle⟩
                    have htail := ih r2 r3 r4 (acc + qk) h
                    have hhead :
                        RatQ.le (RatQ.ofInt qk)
                          (RatQ.mul (RatQ.ofInt lowerScaleS)
                            (RatQ.mul (RatQ.neg (RatQ.add (safeRat na da)
                                       (RatQ.add (safeRat nb db) (RatQ.mul (safeRat na da) (safeRat nb db)))))
                                      (RatQ.ofInt (pk * pk)))) := by
                      unfold safeRat
                      simp only [hda, hdb, ↓reduceDIte]
                      have hrhs :
                          RatQ.mul (RatQ.ofInt lowerScaleS)
                            (RatQ.mul (RatQ.neg (RatQ.add (RatQ.mk na da hda)
                                       (RatQ.add (RatQ.mk nb db hdb) (RatQ.mul (RatQ.mk na da hda) (RatQ.mk nb db hdb)))))
                                      (RatQ.ofInt (pk * pk))) =
                          RatQ.mk (-(na * db + nb * da + na * nb) * pk * pk * lowerScaleS) (da * db) (Int.mul_pos hda hdb) := by
                        apply Quotient.sound
                        change lowerScaleS * (-(na * (db * (da * db)) + (nb * (da * db) + na * nb * db) * da) * (pk * pk)) * (da * db) =
                               (-(na * db + nb * da + na * nb) * pk * pk * lowerScaleS) * (1 * (da * (db * (da * db)) * 1))
                        rw [Int.one_mul, Int.mul_one]
                        have hsimp :
                            -(na * (db * (da * db)) + (nb * (da * db) + na * nb * db) * da) =
                            -(na * db + nb * da + na * nb) * (da * db) := by
                          rw [Int.neg_mul]
                          congr 1
                          rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
                          congr 1
                          · simp only [Int.mul_comm, Int.mul_left_comm]
                          · congr 1 <;> simp only [Int.mul_comm, Int.mul_left_comm]
                        rw [hsimp]
                        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
                      rw [hrhs]
                      apply RatQ.mk_le_mk
                      rw [Int.mul_one]
                      exact hle
                    have hsplit : sumOut - acc = qk + (sumOut - (acc + qk)) := by omega
                    rw [hsplit, ← RatQ.ofInt_add_eq, List.length_cons, finSum_succ_left]
                    simp only [List.getD_cons_zero, List.getD_cons_succ]
                    have h1 := RatQ.add_le_add_left htail (RatQ.ofInt qk)
                    have h2 := RatQ.add_le_add_left hhead
                      (finSum r1.length (fun i =>
                        let (na, da) := r1.getD i (0, 1)
                        let (nb, db) := r2.getD i (0, 1)
                        let pk := r3.getD i 0
                        RatQ.mul (RatQ.ofInt lowerScaleS)
                          (RatQ.mul (RatQ.neg (RatQ.add (safeRat na da)
                                     (RatQ.add (safeRat nb db) (RatQ.mul (safeRat na da) (safeRat nb db)))))
                                    (RatQ.ofInt (pk * pk)))))
                    rw [RatQ.add_comm _ (RatQ.ofInt qk), RatQ.add_comm _ (RatQ.mul _ _)] at h2
                    exact RatQ.le_trans h1 h2
                  · simp at h

theorem checkOffAux_sound (blks : List (Int × Int × Bool)) (p1 p2 qs : List Int) (acc sumOut : Int)
    (h : checkOffAux blks p1 p2 qs acc = (true, sumOut)) :
    RatQ.le (RatQ.ofInt (sumOut - acc))
      (finSum blks.length (fun j =>
        RatQ.mul (RatQ.ofInt lowerScaleS)
          (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blks j))
                    (RatQ.ofInt (p1.getD (2 * j) 0 * p1.getD (2 * j + 1) 0 +
                                 p2.getD (2 * j) 0 * p2.getD (2 * j + 1) 0))))) := by
  induction blks generalizing p1 p2 qs acc with
  | nil =>
      cases p1 with
      | nil => simp [checkOffAux] at h
      | cons _ t1 =>
          cases t1 with
          | cons _ _ => simp [checkOffAux] at h
          | nil =>
              cases p2 with
              | nil => simp [checkOffAux] at h
              | cons _ t2 =>
                  cases t2 with
                  | cons _ _ => simp [checkOffAux] at h
                  | nil =>
                      cases qs with
                      | cons _ _ => simp [checkOffAux] at h
                      | nil =>
                          simp only [checkOffAux, Prod.mk.injEq] at h
                          have hsub : sumOut - acc = 0 := by omega
                          rw [hsub]
                          exact RatQ.le_refl _
  | cons b rb ih =>
      cases p1 with
      | nil => simp [checkOffAux] at h
      | cons pa t1 =>
          cases t1 with
          | nil => simp [checkOffAux] at h
          | cons pb r1 =>
              cases p2 with
              | nil => simp [checkOffAux] at h
              | cons pc t2 =>
                  cases t2 with
                  | nil => simp [checkOffAux] at h
                  | cons pd r2 =>
                      cases qs with
                      | nil => simp [checkOffAux] at h
                      | cons qj rq =>
                          unfold checkOffAux at h
                          dsimp only at h
                          split at h
                          · rename_i hcond
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                            rcases hcond with ⟨hdn, hle⟩
                            have htail := ih r1 r2 rq (acc + qj) h
                            have hhead :
                                RatQ.le (RatQ.ofInt qj)
                                  (RatQ.mul (RatQ.ofInt lowerScaleS)
                                    (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS (b :: rb) 0))
                                              (RatQ.ofInt (pa * pb + pc * pd)))) := by
                              unfold blkS safeRat
                              simp only [List.getD_cons_zero, hdn, ↓reduceDIte]
                              have hrhs :
                                  RatQ.mul (RatQ.ofInt lowerScaleS)
                                    (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (RatQ.mk (blkSn b) (blkDn b) hdn))
                                              (RatQ.ofInt (pa * pb + pc * pd))) =
                                  RatQ.mk (-4 * (pa * pb + pc * pd) * blkSn b * lowerScaleS) (blkDn b) hdn := by
                                apply Quotient.sound
                                change lowerScaleS * (-4 * blkSn b * (pa * pb + pc * pd)) * blkDn b =
                                       (-4 * (pa * pb + pc * pd) * blkSn b * lowerScaleS) * (1 * (1 * blkDn b * 1))
                                rw [Int.one_mul, Int.one_mul, Int.mul_one]
                                simp only [Int.mul_comm, Int.mul_left_comm]
                              rw [hrhs]
                              apply RatQ.mk_le_mk
                              rw [Int.mul_one]
                              exact hle
                            have hsplit : sumOut - acc = qj + (sumOut - (acc + qj)) := by omega
                            rw [hsplit, ← RatQ.ofInt_add_eq, List.length_cons, finSum_succ_left]
                            have htail' :
                                finSum rb.length (fun x =>
                                  RatQ.mul (RatQ.ofInt lowerScaleS)
                                    (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS (b :: rb) (x + 1)))
                                              (RatQ.ofInt ((pa :: pb :: r1).getD (2 * (x + 1)) 0 * (pa :: pb :: r1).getD (2 * (x + 1) + 1) 0 +
                                                           (pc :: pd :: r2).getD (2 * (x + 1)) 0 * (pc :: pd :: r2).getD (2 * (x + 1) + 1) 0)))) =
                                finSum rb.length (fun j =>
                                  RatQ.mul (RatQ.ofInt lowerScaleS)
                                    (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS rb j))
                                              (RatQ.ofInt (r1.getD (2 * j) 0 * r1.getD (2 * j + 1) 0 +
                                                           r2.getD (2 * j) 0 * r2.getD (2 * j + 1) 0)))) := by
                              apply finSum_congr; intro x _
                              have h2x0 : 2 * (x + 1) = (2 * x) + 2 := by omega
                              simp only [blkS, h2x0, List.getD_cons_succ]
                            rw [htail']
                            simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
                            have h1 := RatQ.add_le_add_left htail (RatQ.ofInt qj)
                            have h2 := RatQ.add_le_add_left hhead
                              (finSum rb.length (fun j =>
                                RatQ.mul (RatQ.ofInt lowerScaleS)
                                  (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS rb j))
                                            (RatQ.ofInt (r1.getD (2 * j) 0 * r1.getD (2 * j + 1) 0 +
                                                         r2.getD (2 * j) 0 * r2.getD (2 * j + 1) 0)))))
                            rw [RatQ.add_comm _ (RatQ.ofInt qj), RatQ.add_comm _ (RatQ.mul _ _)] at h2
                            exact RatQ.le_trans h1 h2
                          · simp at h

theorem getD_reverse {α : Type} (xs : List α) (d : α) (k : Nat) (hk : k < xs.length) :
    xs.reverse.getD k d = xs.getD (xs.length - 1 - k) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h1 : k < xs.reverse.length := by rw [List.length_reverse]; exact hk
  have h2 : xs.length - 1 - k < xs.length := by omega
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_reverse]

/-- MASTER FINITE-DIMENSIONAL QUANTUM LOWER-BOUND SOUNDNESS THEOREM:
    If `checkLowerBound blocks psiL qDiag qOff tNum tDen = true`, then there exists an explicit
    `(2 * blocks.length + 1)`-dimensional bipartite quantum strategy `S` (`A_x^T = A_x`, `A_x^2 = I_d`,
    `B_y = A_y`) whose induced `QuantumState ratRing` achieves:
      `4 * tNum <= tDen * evalI3322Scaled4 ratRing S.toQuantumState` (i.e. `omega(I_3322) >= tNum / tDen`)! -/
theorem blockChain_lower_sound (blocks : List (Int × Int × Bool)) (psiL qDiag qOff : List Int)
    (tNum tDen : Int)
    (hchk : checkLowerBound blocks psiL qDiag qOff tNum tDen = true) :
    ∃ (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
      (hlen : psiL.length = 2 * blocks.length + 1)
      (hpos : 0 < sumSq psiL 0),
      let S := blockChainStrategy blocks psiL hvalid hlen hpos
      RatQ.le (RatQ.ofInt (4 * tNum))
        (RatQ.mul (RatQ.ofInt tDen) (evalI3322Scaled4 RatQ.ratRing S.toQuantumState)) := by
  unfold checkLowerBound at hchk
  dsimp only at hchk
  cases hD : checkDiagAux (buildSDiag blocks) (buildSDiag blocks).reverse psiL qDiag 0 with
  | mk okD sumD =>
      cases hO : checkOffAux blocks psiL psiL.reverse qOff 0 with
      | mk okO sumO =>
          rw [hD, hO] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨htDen, hpos⟩, hlen⟩, hvalid⟩, hokD⟩, hokO⟩, hineq⟩
          subst hokD; subst hokO
          refine ⟨hvalid, hlen, hpos, ?_⟩
          intro S
          have hDiag := checkDiagAux_sound _ _ _ _ 0 sumD hD
          have hOff := checkOffAux_sound _ _ _ _ 0 sumO hO
          rw [Int.sub_zero] at hDiag hOff
          rw [buildSDiag_length] at hDiag
          -- Match hDiag RHS to the diagonal term of blockChain_eval_tridiag!
          have hDiagMatch :
              finSum (2 * blocks.length + 1) (fun i =>
                let (na, da) := (buildSDiag blocks).getD i (0, 1)
                let (nb, db) := (buildSDiag blocks).reverse.getD i (0, 1)
                let pk := psiL.getD i 0
                RatQ.mul (RatQ.ofInt lowerScaleS)
                  (RatQ.mul (RatQ.neg (RatQ.add (safeRat na da)
                             (RatQ.add (safeRat nb db) (RatQ.mul (safeRat na da) (safeRat nb db)))))
                            (RatQ.ofInt (pk * pk)))) =
              RatQ.mul (RatQ.ofInt lowerScaleS)
                (finSum (2 * blocks.length + 1) (fun k =>
                  RatQ.mul (RatQ.neg (RatQ.add (sDiagRat blocks k)
                             (RatQ.add (sDiagRat blocks (2 * blocks.length - k))
                                       (RatQ.mul (sDiagRat blocks k) (sDiagRat blocks (2 * blocks.length - k))))))
                           (RatQ.ofInt (psiL.getD k 0 * psiL.getD k 0)))) := by
            rw [finSum_mul_left]
            apply finSum_congr; intro k hk
            have hkL : k < (buildSDiag blocks).length := by rw [buildSDiag_length]; exact hk
            have hrevK : (buildSDiag blocks).reverse.getD k (0, 1) =
                         (buildSDiag blocks).getD (2 * blocks.length - k) (0, 1) := by
              rw [getD_reverse _ _ k hkL, buildSDiag_length]
              have hsub : 2 * blocks.length + 1 - 1 - k = 2 * blocks.length - k := by omega
              rw [hsub]
            rw [hrevK]
            have h1 := buildSDiag_getD blocks k hk
            have h2 := buildSDiag_getD blocks (2 * blocks.length - k) (by omega)
            dsimp only at h1 h2 ⊢
            rw [h1, h2]
          -- Match hOff RHS to the off-diagonal term of blockChain_eval_tridiag!
          have hOffMatch :
              finSum blocks.length (fun j =>
                RatQ.mul (RatQ.ofInt lowerScaleS)
                  (RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blocks j))
                            (RatQ.ofInt (psiL.getD (2 * j) 0 * psiL.getD (2 * j + 1) 0 +
                                         psiL.reverse.getD (2 * j) 0 * psiL.reverse.getD (2 * j + 1) 0)))) =
              RatQ.mul (RatQ.ofInt lowerScaleS)
                (finSum blocks.length (fun j =>
                  RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blocks j))
                           (RatQ.ofInt (psiL.getD (2 * j) 0 * psiL.getD (2 * j + 1) 0 +
                                        psiL.getD (2 * blocks.length - 2 * j) 0 *
                                        psiL.getD (2 * blocks.length - 2 * j - 1) 0)))) := by
            rw [finSum_mul_left]
            apply finSum_congr; intro j hj
            have h1 : 2 * j < psiL.length := by omega
            have h2 : 2 * j + 1 < psiL.length := by omega
            rw [getD_reverse psiL 0 (2 * j) h1, getD_reverse psiL 0 (2 * j + 1) h2, hlen]
            have hs1 : 2 * blocks.length + 1 - 1 - 2 * j = 2 * blocks.length - 2 * j := by omega
            have hs2 : 2 * blocks.length + 1 - 1 - (2 * j + 1) = 2 * blocks.length - 2 * j - 1 := by omega
            rw [hs1, hs2]
          rw [hDiagMatch] at hDiag
          rw [hOffMatch] at hOff
          -- Combine hDiag + hOff and substitute blockChain_eval_tridiag!
          have hsumLe :
              RatQ.le (RatQ.ofInt (sumD + sumO))
                (RatQ.mul (RatQ.ofInt lowerScaleS)
                  (RatQ.mul (RatQ.ofInt S.normDen)
                    (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4)))) := by
            rw [← RatQ.ofInt_add_eq, blockChain_eval_tridiag blocks psiL hvalid hlen hpos,
                RatQ.left_distrib]
            have h1 := RatQ.add_le_add_left hOff (RatQ.ofInt sumD)
            have h2 := RatQ.add_le_add_left hDiag
              (RatQ.mul (RatQ.ofInt lowerScaleS)
                (finSum blocks.length (fun j =>
                  RatQ.mul (RatQ.mul (RatQ.ofInt (-4)) (blkS blocks j))
                           (RatQ.ofInt (psiL.getD (2 * j) 0 * psiL.getD (2 * j + 1) 0 +
                                        psiL.getD (2 * blocks.length - 2 * j) 0 *
                                        psiL.getD (2 * blocks.length - 2 * j - 1) 0)))))
            rw [RatQ.add_comm _ (RatQ.ofInt sumD),
                RatQ.add_comm (RatQ.mul (RatQ.ofInt lowerScaleS) (finSum blocks.length _))] at h2
            exact RatQ.le_trans h1 h2
          -- Multiply both sides by tDen > 0 and chain with hineq!
          have hmulT :
              RatQ.le (RatQ.ofInt ((4 * tNum + 4 * tDen) * S.normDen * lowerScaleS))
                (RatQ.mul (RatQ.ofInt tDen)
                  (RatQ.mul (RatQ.ofInt lowerScaleS)
                    (RatQ.mul (RatQ.ofInt S.normDen)
                      (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4))))) := by
            have h1 : RatQ.le (RatQ.ofInt ((4 * tNum + 4 * tDen) * S.normDen * lowerScaleS))
                              (RatQ.ofInt ((sumD + sumO) * tDen)) := by
              apply RatQ.mk_le_mk
              rw [Int.mul_one, Int.mul_one]
              exact hineq
            have h2 : RatQ.le (RatQ.mul (RatQ.ofInt tDen) (RatQ.ofInt (sumD + sumO)))
                              (RatQ.mul (RatQ.ofInt tDen)
                                (RatQ.mul (RatQ.ofInt lowerScaleS)
                                  (RatQ.mul (RatQ.ofInt S.normDen)
                                    (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4))))) := by
              have hsub := RatQ.add_le_add_left hsumLe (RatQ.neg (RatQ.ofInt (sumD + sumO)))
              rw [RatQ.add_left_neg] at hsub
              have hm := RatQ.mul_nonneg ((RatQ.ofInt_nonneg_iff tDen).mpr (by omega)) hsub
              rw [RatQ.left_distrib, RatQ.mul_neg, RatQ.add_comm] at hm
              exact RatQ.le_of_sub_nonneg hm
            rw [RatQ.ofInt_mul_eq, Int.mul_comm tDen] at h2
            exact RatQ.le_trans h1 h2
          -- Cancel positive factor `S.normDen * lowerScaleS` via `invPos`!
          have hscalePos : 0 < S.normDen * lowerScaleS := Int.mul_pos hpos (by decide)
          have hcancelScale :
              RatQ.le (RatQ.ofInt (4 * tNum + 4 * tDen))
                (RatQ.mul (RatQ.ofInt tDen)
                  (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4))) := by
            have hsub := RatQ.add_le_add_left hmulT
              (RatQ.neg (RatQ.ofInt ((4 * tNum + 4 * tDen) * S.normDen * lowerScaleS)))
            rw [RatQ.add_left_neg] at hsub
            have hm := RatQ.mul_nonneg (RatQ.invPos_nonneg _ hscalePos) hsub
            rw [RatQ.left_distrib, RatQ.mul_neg, RatQ.add_comm] at hm
            have hfinal := RatQ.le_of_sub_nonneg hm
            have hL :
                RatQ.mul (RatQ.invPos (S.normDen * lowerScaleS) hscalePos)
                  (RatQ.ofInt ((4 * tNum + 4 * tDen) * S.normDen * lowerScaleS)) =
                RatQ.ofInt (4 * tNum + 4 * tDen) := by
              rw [Int.mul_assoc, ← RatQ.ofInt_mul_eq, RatQ.mul_comm (RatQ.invPos _ _),
                  RatQ.mul_assoc, RatQ.mul_invPos_cancel, RatQ.mul_one]
            have hR :
                RatQ.mul (RatQ.invPos (S.normDen * lowerScaleS) hscalePos)
                  (RatQ.mul (RatQ.ofInt tDen)
                    (RatQ.mul (RatQ.ofInt lowerScaleS)
                      (RatQ.mul (RatQ.ofInt S.normDen)
                        (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4))))) =
                RatQ.mul (RatQ.ofInt tDen)
                  (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4)) := by
              calc RatQ.mul (RatQ.invPos (S.normDen * lowerScaleS) hscalePos)
                     (RatQ.mul (RatQ.ofInt tDen)
                       (RatQ.mul (RatQ.ofInt lowerScaleS)
                         (RatQ.mul (RatQ.ofInt S.normDen)
                           (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4)))))
                  = RatQ.mul (RatQ.mul (RatQ.ofInt (S.normDen * lowerScaleS))
                                       (RatQ.invPos (S.normDen * lowerScaleS) hscalePos))
                      (RatQ.mul (RatQ.ofInt tDen)
                        (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4))) := by
                      rw [← RatQ.ofInt_mul_eq]
                      simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
              _ = RatQ.mul (RatQ.ofInt tDen)
                    (RatQ.add (evalI3322Scaled4 RatQ.ratRing S.toQuantumState) (RatQ.ofInt 4)) := by
                    rw [RatQ.mul_invPos_cancel, RatQ.one_mul]
            rw [hL, hR] at hfinal
            exact hfinal
          -- Finally subtract `4 * tDen` from both sides!
          rw [← RatQ.ofInt_add_eq, RatQ.left_distrib, RatQ.ofInt_mul_eq, Int.mul_comm tDen 4] at hcancelScale
          have hsub4 := RatQ.add_le_add_left hcancelScale (RatQ.neg (RatQ.ofInt (4 * tDen)))
          rw [RatQ.add_comm (RatQ.ofInt (4 * tNum)), ← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add,
              RatQ.add_comm (RatQ.mul _ _), ← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add] at hsub4
          exact hsub4

/-- Direct corollary avoiding proof-term unfolding when concrete `hvalid`, `hlen`, `hpos` are supplied. -/
theorem blockChain_lower_sound_for (blocks : List (Int × Int × Bool)) (psiL qDiag qOff : List Int)
    (tNum tDen : Int)
    (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
    (hlen : psiL.length = 2 * blocks.length + 1)
    (hpos : 0 < sumSq psiL 0)
    (hchk : checkLowerBound blocks psiL qDiag qOff tNum tDen = true) :
    RatQ.le (RatQ.ofInt (4 * tNum))
      (RatQ.mul (RatQ.ofInt tDen)
        (evalI3322Scaled4 RatQ.ratRing (blockChainStrategy blocks psiL hvalid hlen hpos).toQuantumState)) := by
  rcases blockChain_lower_sound blocks psiL qDiag qOff tNum tDen hchk with ⟨_, _, _, hle⟩
  exact hle

theorem blockChain_lower_sound_dim (d : Nat) (blocks : List (Int × Int × Bool)) (psiL qDiag qOff : List Int)
    (tNum tDen : Int)
    (hdim : 2 * blocks.length + 1 = d)
    (hvalid : blocks.all (fun (p, q, fl) => checkBlock p q fl) = true)
    (hlen : psiL.length = 2 * blocks.length + 1)
    (hpos : 0 < sumSq psiL 0)
    (hchk : checkLowerBound blocks psiL qDiag qOff tNum tDen = true) :
    RatQ.le (RatQ.ofInt (4 * tNum))
      (RatQ.mul (RatQ.ofInt tDen)
        (evalI3322Scaled4 RatQ.ratRing
          ((blockChainStrategy blocks psiL hvalid hlen hpos).castDim hdim).toQuantumState)) := by
  rw [FiniteQuantumStrategy.castDim_toQuantumState]
  exact blockChain_lower_sound_for blocks psiL qDiag qOff tNum tDen hvalid hlen hpos hchk

attribute [irreducible] finSum

end I3322
