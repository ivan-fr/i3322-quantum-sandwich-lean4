import I3322.Algebra

/-!
  Complete Formal Soundness Bridge from Moment-Sharded Pure-Kernel Certificates
  to Universal Commuting-Operator Quantum Upper Bounds in C_qc.

  Zero external dependencies, zero sorry, zero native_decide.
-/

namespace I3322

/-- A single moment equation record:
    - `word`: canonical moment m_mu
    - `cells`: sorted upper-triangular cells (i, j) (i <= j < N) reducing to m_mu
    - `dd`: optional 2-term DD square `(w_dd, i, j, sgn)` attached to this moment (for mu >= 1)
    - `target`: expected integer coefficient of m_mu in G * (beta_hi * 1 - I_3322^sym). -/
structure MomRecord where
  word : NcWord
  cells : List (Nat × Nat)
  dd : Option (Int × Nat × Nat × Int)
  target : Int

/-- Contribution of a moment record's DD square to its own moment (for mu >= 1). -/
def MomRecord.ddSelf (rec : MomRecord) : Int :=
  match rec.dd with
  | none => 0
  | some (w, _, _, sgn) => 2 * sgn * w

/-- Weight of a moment record's DD square (contributes 2 * w to the identity moment []). -/
def MomRecord.ddWeight (rec : MomRecord) : Int :=
  match rec.dd with
  | none => 0
  | some (w, _, _, _) => w

/-- Check that every DD square attached to a non-identity moment is valid and strictly positive. -/
def checkDdRecord (basis : CTrie NcWord) (rec : MomRecord) : Bool :=
  match rec.dd with
  | none => true
  | some (w, i, j, sgn) =>
      let wi := CTrie.get 8 i basis
      let wj := CTrie.get 8 j basis
      decide (0 < w) &&
      decide (sgn * sgn == 1) &&
      (mulWord (adjWord wi) wi == []) &&
      (mulWord (adjWord wj) wj == []) &&
      (canonMom (mulWord (adjWord wi) wj) == rec.word) &&
      (canonMom (mulWord (adjWord wj) wi) == rec.word)

/-- Check that all cells (i, j) of a moment record satisfy canonMom(w_i^dag w_j) = canonMom(w_j^dag w_i) = m_mu. -/
def checkWordRecord (basis : CTrie NcWord) (rec : MomRecord) : Bool :=
  rec.cells.all (fun (i, j) =>
    let wi := CTrie.get 8 i basis
    let wj := CTrie.get 8 j basis
    (canonMom (mulWord (adjWord wi) wj) == rec.word) &&
    (canonMom (mulWord (adjWord wj) wi) == rec.word))

/-- Check that a batch of non-identity moment records satisfies the exact NC-SOS equation:
    2 * evalMoment ws cols cells + ddSelf == target. -/
def checkNonIdMomentBatch (ws : List Int) (cols : CTrie (List Int)) (recs : List MomRecord) : Bool :=
  recs.all (fun rec => 2 * evalMoment ws cols rec.cells + rec.ddSelf == rec.target)

/-- Exact helper: build upper-triangular pairs starting at offset `start` of length `len`. -/
def upperPairsFrom (start : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | len + 1 =>
      ((start, start) :: (List.range len).map (fun d => (start, start + 1 + d))) ++
      upperPairsFrom (start + 1) len

/-- Exact helper: build list [start, start+1, ..., start+len-1]. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => start :: rangeFrom (start + 1) len

theorem rangeFrom_eq_map_range (start len : Nat) :
    rangeFrom start len = (List.range len).map (fun d => start + d) := by
  induction len generalizing start with
  | zero => rfl
  | succ k ih =>
      simp only [rangeFrom, List.range_succ_eq_map, List.map_cons, List.map_map]
      rw [Nat.add_zero, ih (start + 1)]
      congr 1
      apply List.map_congr_left
      intro d _
      change start + 1 + d = start + (d + 1)
      omega

theorem upperSqSum_rangeFrom {R : Type} (r : OrderedCommRing R) (mu : NcWord → R)
    (wFn : Nat → NcWord) (cFn : Nat → Int) (start len : Nat) :
    upperSqSum r mu ((rangeFrom start len).map (fun i => (wFn i, cFn i))) =
    r.sumList ((upperPairsFrom start len).map (fun (i, j) =>
      if i == j then
        r.mul (r.ofInt (cFn i * cFn i)) (mu (mulWord (adjWord (wFn i)) (wFn i)))
      else
        r.mul (r.ofInt (cFn i * cFn j))
          (r.add (mu (mulWord (adjWord (wFn i)) (wFn j)))
                 (mu (mulWord (adjWord (wFn j)) (wFn i)))))) := by
  induction len generalizing start with
  | zero => rfl
  | succ k ih =>
      simp only [rangeFrom, List.map_cons, upperSqSum, upperPairsFrom, List.map_append,
                 r.sumList_append, OrderedCommRing.sumList, beq_self_eq_true, ↓reduceIte]
      rw [ih (start + 1), r.add_assoc]
      congr 1
      congr 1
      rw [rangeFrom_eq_map_range (start + 1) k, List.map_map, List.map_map, List.map_map]
      apply r.sumList_congr
      intro d _
      have hne : (start == start + 1 + d) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp only [Function.comp_apply, hne, Bool.false_eq_true, ↓reduceIte]

/-- Pairwise basis expectation helper: for i == j gives mu(w_i^dag w_i),
    for i != j gives mu(w_i^dag w_j) + mu(w_j^dag w_i). -/
def pairMu {R : Type} (r : OrderedCommRing R) (mu : NcWord → R)
    (basis : CTrie NcWord) (p : Nat × Nat) : R :=
  let wi := CTrie.get 8 p.1 basis
  let wj := CTrie.get 8 p.2 basis
  if p.1 == p.2 then mu (mulWord (adjWord wi) wi)
  else r.add (mu (mulWord (adjWord wi) wj)) (mu (mulWord (adjWord wj) wi))

/-- When both w_i^dag w_j and w_j^dag w_i have canonical moment m,
    pairMu(i, j) simplifies to (if i == j then 1 else 2) * mu(m). -/
theorem pairMu_eq_moment {R : Type} {r : OrderedCommRing R} (st : QuantumState r)
    (basis : CTrie NcWord) (p : Nat × Nat) (m : NcWord)
    (hij : canonMom (mulWord (adjWord (CTrie.get 8 p.1 basis)) (CTrie.get 8 p.2 basis)) = m)
    (hji : canonMom (mulWord (adjWord (CTrie.get 8 p.2 basis)) (CTrie.get 8 p.1 basis)) = m) :
    pairMu r st.mu basis p =
    r.mul (r.ofInt (if p.1 == p.2 then 1 else 2)) (st.mu m) := by
  unfold pairMu
  dsimp only
  by_cases heq : (p.1 == p.2) = true
  · simp only [heq, ↓reduceIte]
    have hpeq : p.1 = p.2 := beq_iff_eq.mp heq
    rw [hpeq] at hij
    have hm : st.mu (mulWord (adjWord (CTrie.get 8 p.2 basis)) (CTrie.get 8 p.2 basis)) = st.mu m := by
      rw [← hij, st.mu_canonMom]
    rw [hpeq, hm, r.ofInt_one, r.one_mul]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have h1 : st.mu (mulWord (adjWord (CTrie.get 8 p.1 basis)) (CTrie.get 8 p.2 basis)) = st.mu m := by
      rw [← hij, st.mu_canonMom]
    have h2 : st.mu (mulWord (adjWord (CTrie.get 8 p.2 basis)) (CTrie.get 8 p.1 basis)) = st.mu m := by
      rw [← hji, st.mu_canonMom]
    rw [h1, h2]
    have h2eq : (2 : Int) = 1 + 1 := rfl
    rw [h2eq, r.ofInt_add, r.ofInt_one, r.right_distrib, r.one_mul]

/-- The k-th primary square polynomial built from column trie `cols`. -/
def primarySquarePoly (n : Nat) (basis : CTrie NcWord) (cols : CTrie (List Int)) (k : Nat) :
    List (NcWord × Int) :=
  (rangeFrom 0 n).map (fun i => (CTrie.get 8 i basis, (CTrie.get 8 i cols).getD k 0))

/-- Helper: sum over k in range ws.length of ofInt(ws[k] * col_i[k] * col_j[k]) = ofInt(dot3 ws col_i col_j 0). -/
theorem sumList_range_eq_zip_dot3 {R : Type} (r : OrderedCommRing R)
    (ws as bs : List Int) (h1 : ws.length = as.length) (h2 : as.length = bs.length) :
    r.sumList ((rangeFrom 0 ws.length).map (fun k =>
      r.ofInt (ws.getD k 0 * as.getD k 0 * bs.getD k 0))) =
    r.ofInt (dot3 ws as bs 0) := by
  rw [dot3_eq_sum r ws as bs h1 h2]
  have hshift : ∀ (start : Nat) (wL aL bL : List Int),
      wL.length = aL.length → aL.length = bL.length →
      r.sumList ((rangeFrom 0 wL.length).map (fun k =>
        r.ofInt (wL.getD k 0 * aL.getD k 0 * bL.getD k 0))) =
      r.sumList ((List.zip wL (List.zip aL bL)).map (fun (w, a, b) => r.ofInt (w * a * b))) := by
    intro _ wL
    induction wL with
    | nil =>
        intro aL bL ha hb
        cases aL with
        | nil =>
            cases bL with
            | nil => rfl
            | cons _ _ => simp at hb
        | cons _ _ => simp at ha
    | cons w wt ih =>
        intro aL bL ha hb
        cases aL with
        | nil => simp at ha
        | cons a atail =>
            cases bL with
            | nil => simp at hb
            | cons b btail =>
                simp only [List.length_cons, Nat.succ.injEq] at ha hb
                simp only [List.length_cons, rangeFrom, List.map_cons, List.zip_cons_cons,
                           OrderedCommRing.sumList, List.getD_cons_zero]
                congr 1
                rw [rangeFrom_eq_map_range 1 wt.length, List.map_map]
                have hrw :
                    ((List.range wt.length).map (fun d =>
                      r.ofInt ((w :: wt).getD (1 + d) 0 * (a :: atail).getD (1 + d) 0 * (b :: btail).getD (1 + d) 0))) =
                    ((rangeFrom 0 wt.length).map (fun k =>
                      r.ofInt (wt.getD k 0 * atail.getD k 0 * btail.getD k 0))) := by
                  rw [rangeFrom_eq_map_range 0 wt.length, List.map_map]
                  apply List.map_congr_left
                  intro d _
                  have h1d : 1 + d = d + 1 := Nat.add_comm 1 d
                  simp only [Function.comp_apply, Nat.zero_add, h1d, List.getD_cons_succ]
                change r.sumList ((List.range wt.length).map (fun d =>
                      r.ofInt ((w :: wt).getD (1 + d) 0 * (a :: atail).getD (1 + d) 0 * (b :: btail).getD (1 + d) 0))) = _
                rw [hrw]
                exact ih atail btail ha hb
  exact hshift 0 ws as bs h1 h2

/-- Master identity for primary squares:
    sum_{k < ws.length} 2 * ws[k] * evalSq(S_k)
      = sum_{(i, j) in upperPairsFrom 0 n} 2 * dot3(ws, col_i, col_j) * pairMu(i, j). -/
theorem primary_sos_eq_upper_sum {R : Type} {r : OrderedCommRing R} (st : QuantumState r)
    (n : Nat) (basis : CTrie NcWord) (ws : List Int) (cols : CTrie (List Int))
    (hcolLen : ∀ i, i < n → (CTrie.get 8 i cols).length = ws.length) :
    r.sumList ((rangeFrom 0 ws.length).map (fun k =>
      r.mul (r.ofInt (2 * ws.getD k 0))
            (evalSq r st.mu (primarySquarePoly n basis cols k)))) =
    r.sumList ((upperPairsFrom 0 n).map (fun p =>
      r.mul (r.ofInt (2 * dot3 ws (CTrie.get 8 p.1 cols) (CTrie.get 8 p.2 cols) 0))
            (pairMu r st.mu basis p))) := by
  -- Step 1: rewrite each evalSq as upperPairsFrom 0 n sum
  have hstep1 :
      r.sumList ((rangeFrom 0 ws.length).map (fun k =>
        r.mul (r.ofInt (2 * ws.getD k 0))
              (evalSq r st.mu (primarySquarePoly n basis cols k)))) =
      r.sumList ((rangeFrom 0 ws.length).map (fun k =>
        r.sumList ((upperPairsFrom 0 n).map (fun p =>
          r.mul (r.ofInt (2 * ws.getD k 0 *
                (CTrie.get 8 p.1 cols).getD k 0 *
                (CTrie.get 8 p.2 cols).getD k 0))
                (pairMu r st.mu basis p))))) := by
    apply r.sumList_congr
    intro k _
    unfold primarySquarePoly
    rw [evalSq_eq_upperSqSum, upperSqSum_rangeFrom, r.sumList_mul_left]
    apply r.sumList_congr
    intro p _
    unfold pairMu
    dsimp only
    by_cases heq : (p.1 == p.2) = true
    · have hpeq : p.1 = p.2 := beq_iff_eq.mp heq
      simp only [hpeq, beq_self_eq_true, ↓reduceIte]
      rw [← r.mul_assoc, ← r.ofInt_mul]
      have hint : 2 * ws.getD k 0 * ((CTrie.get 8 p.2 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0) =
                  2 * ws.getD k 0 * (CTrie.get 8 p.2 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0 := by
        rw [← Int.mul_assoc]
      rw [hint]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rw [← r.mul_assoc, ← r.ofInt_mul]
      have hint : 2 * ws.getD k 0 * ((CTrie.get 8 p.1 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0) =
                  2 * ws.getD k 0 * (CTrie.get 8 p.1 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0 := by
        rw [← Int.mul_assoc]
      rw [hint]
  rw [hstep1, r.sumList_comm]
  -- Step 2: for each pair p = (i, j) in upperPairsFrom 0 n, collapse sum over k into dot3!
  have hp_bounds : ∀ (start len : Nat) (p : Nat × Nat),
      p ∈ upperPairsFrom start len → p.1 < start + len ∧ p.2 < start + len := by
    intro start len
    induction len generalizing start with
    | zero => intro p hp; simp [upperPairsFrom] at hp
    | succ l ih =>
        intro p hp
        simp only [upperPairsFrom, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hp
        rcases hp with (rfl | ⟨d, hd, rfl⟩) | hp2
        · omega
        · omega
        · have hrec := ih (start + 1) p hp2
          omega
  apply r.sumList_congr
  intro p hp
  have hb := hp_bounds 0 n p hp
  rw [Nat.zero_add] at hb
  have hlen1 : ws.length = (CTrie.get 8 p.1 cols).length := (hcolLen p.1 hb.1).symm
  have hlen2 : (CTrie.get 8 p.1 cols).length = (CTrie.get 8 p.2 cols).length := by
    rw [hcolLen p.1 hb.1, hcolLen p.2 hb.2]
  have hfactor :
      r.sumList ((rangeFrom 0 ws.length).map (fun k =>
        r.mul (r.ofInt (2 * ws.getD k 0 * (CTrie.get 8 p.1 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0))
              (pairMu r st.mu basis p))) =
      r.mul (r.mul (r.ofInt 2)
        (r.sumList ((rangeFrom 0 ws.length).map (fun k =>
          r.ofInt (ws.getD k 0 * (CTrie.get 8 p.1 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0)))))
        (pairMu r st.mu basis p) := by
    rw [r.sumList_mul_left, r.sumList_mul_right]
    apply r.sumList_congr
    intro k _
    rw [← r.ofInt_mul]
    have hint : 2 * (ws.getD k 0 * (CTrie.get 8 p.1 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0) =
                2 * ws.getD k 0 * (CTrie.get 8 p.1 cols).getD k 0 * (CTrie.get 8 p.2 cols).getD k 0 := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    rw [hint]
  rw [hfactor, sumList_range_eq_zip_dot3 r ws _ _ hlen1 hlen2, ← r.ofInt_mul]

/-- Primary square contribution summed over one moment's cells collapses to
    `2 * evalMoment ws cols cells * mu(m_mu)`. -/
theorem cells_sum_eq_evalMoment {R : Type} {r : OrderedCommRing R} (st : QuantumState r)
    (basis : CTrie NcWord) (ws : List Int) (cols : CTrie (List Int))
    (rec : MomRecord)
    (hwords : checkWordRecord basis rec = true) :
    r.sumList (rec.cells.map (fun p =>
      r.mul (r.ofInt (2 * dot3 ws (CTrie.get 8 p.1 cols) (CTrie.get 8 p.2 cols) 0))
            (pairMu r st.mu basis p))) =
    r.mul (r.ofInt (2 * evalMoment ws cols rec.cells)) (st.mu rec.word) := by
  unfold evalMoment
  rw [r.ofInt_mul, r.sumList_ofInt_foldl, r.sumList_mul_left, r.sumList_mul_right]
  apply r.sumList_congr
  intro p hp
  unfold checkWordRecord at hwords
  have hpcheck := List.all_eq_true.mp hwords p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hpcheck
  rw [pairMu_eq_moment st basis p rec.word hpcheck.1 hpcheck.2]
  rw [← r.mul_assoc, ← r.ofInt_mul, ← r.ofInt_mul]
  congr 1
  by_cases heq : (p.1 == p.2) = true
  · simp only [heq, ↓reduceIte]
    rw [Int.mul_one]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    rw [Int.mul_comm (2 * dot3 ws (CTrie.get 8 p.1 cols) (CTrie.get 8 p.2 cols) 0) 2]

/-- Total SOS expectation (primary squares + DD squares) is non-negative for EVERY QuantumState! -/
def totalSosEval {R : Type} (r : OrderedCommRing R) (st : QuantumState r)
    (n : Nat) (basis : CTrie NcWord) (ws : List Int) (cols : CTrie (List Int))
    (nonIdRecs : List MomRecord) : R :=
  let primSum := r.sumList ((rangeFrom 0 ws.length).map (fun k =>
    r.mul (r.ofInt (2 * ws.getD k 0))
          (evalSq r st.mu (primarySquarePoly n basis cols k))))
  let ddSum := r.sumList (nonIdRecs.map (fun rec =>
    match rec.dd with
    | none => r.zero
    | some (w, i, j, sgn) =>
        r.mul (r.ofInt w) (evalSq r st.mu [(CTrie.get 8 i basis, 1), (CTrie.get 8 j basis, sgn)])))
  r.add primSum ddSum

theorem totalSosEval_nonneg {R : Type} {r : OrderedCommRing R} (st : QuantumState r)
    (n : Nat) (basis : CTrie NcWord) (ws : List Int) (cols : CTrie (List Int))
    (nonIdRecs : List MomRecord)
    (hws : ws.all (fun w => decide (0 < w)) = true)
    (hdd : nonIdRecs.all (checkDdRecord basis) = true) :
    r.le r.zero (totalSosEval r st n basis ws cols nonIdRecs) := by
  unfold totalSosEval
  apply r.add_nonneg
  · apply r.sumList_nonneg
    intro k hk
    have hklt : k < ws.length := by
      rw [rangeFrom_eq_map_range, List.mem_map] at hk
      rcases hk with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      omega
    have hwpos : 0 < ws.getD k 0 := by
      have hmem : ws.getD k 0 ∈ ws := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
        exact List.getElem_mem hklt
      have hall := List.all_eq_true.mp hws (ws.getD k 0) hmem
      exact of_decide_eq_true hall
    apply r.mul_nonneg
    · exact r.ofInt_nonneg (by omega)
    · exact st.mu_sos_nonneg _
  · apply r.sumList_nonneg
    intro rec hrec
    have hchk := List.all_eq_true.mp hdd rec hrec
    unfold checkDdRecord at hchk
    cases hd : rec.dd with
    | none => exact r.le_refl r.zero
    | some q =>
        rcases q with ⟨w, i, j, sgn⟩
        rw [hd] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        apply r.mul_nonneg
        · exact r.ofInt_nonneg (by omega)
        · exact st.mu_sos_nonneg _

/-- Exact evaluation of the DD sum splits into `2 * sum(w_dd) * mu([])` plus `sum(ddSelf * mu(m_mu))`. -/
theorem ddSum_eq_split {R : Type} {r : OrderedCommRing R} (st : QuantumState r)
    (basis : CTrie NcWord) (nonIdRecs : List MomRecord)
    (hdd : nonIdRecs.all (checkDdRecord basis) = true) :
    r.sumList (nonIdRecs.map (fun rec =>
      match rec.dd with
      | none => r.zero
      | some (w, i, j, sgn) =>
          r.mul (r.ofInt w) (evalSq r st.mu [(CTrie.get 8 i basis, 1), (CTrie.get 8 j basis, sgn)]))) =
    r.add
      (r.mul (r.ofInt (2 * nonIdRecs.foldl (fun acc rec => acc + rec.ddWeight) 0)) (st.mu []))
      (r.sumList (nonIdRecs.map (fun rec => r.mul (r.ofInt rec.ddSelf) (st.mu rec.word)))) := by
  have hmap :
      r.sumList (nonIdRecs.map (fun rec =>
        match rec.dd with
        | none => r.zero
        | some (w, i, j, sgn) =>
            r.mul (r.ofInt w) (evalSq r st.mu [(CTrie.get 8 i basis, 1), (CTrie.get 8 j basis, sgn)]))) =
      r.sumList (nonIdRecs.map (fun rec =>
        r.add (r.mul (r.ofInt (2 * rec.ddWeight)) (st.mu []))
              (r.mul (r.ofInt rec.ddSelf) (st.mu rec.word)))) := by
    apply r.sumList_congr
    intro rec hrec
    have hchk := List.all_eq_true.mp hdd rec hrec
    unfold checkDdRecord at hchk
    cases hd : rec.dd with
    | none =>
        simp only [MomRecord.ddWeight, MomRecord.ddSelf, hd]
        rw [Int.mul_zero, r.ofInt_zero, r.zero_mul, r.zero_add, r.zero_mul]
    | some q =>
        rcases q with ⟨w, i, j, sgn⟩
        rw [hd] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨_, hsgn⟩, hii⟩, hjj⟩, hij⟩, hji⟩
        dsimp only
        rw [st.evalSq_dd_pair _ _ rec.word sgn hsgn hii hjj hij hji]
        rw [r.left_distrib, ← r.mul_assoc, ← r.mul_assoc, ← r.ofInt_mul, ← r.ofInt_mul]
        simp only [MomRecord.ddWeight, MomRecord.ddSelf, hd]
        have h1 : w * 2 = 2 * w := Int.mul_comm w 2
        have h2 : w * (2 * sgn) = 2 * sgn * w := Int.mul_comm w (2 * sgn)
        rw [h1, h2]
  rw [hmap, r.sumList_map_add]
  congr 1
  rw [r.ofInt_mul, r.sumList_ofInt_foldl, r.sumList_mul_left, r.sumList_mul_right]
  apply r.sumList_congr
  intro rec _
  rw [← r.ofInt_mul]

/-- Helper: filtering out zero-target moments preserves the weighted sum. -/
theorem sumList_filter_nonzero {R : Type} (r : OrderedCommRing R) (mu : NcWord → R)
    (recs : List MomRecord) :
    r.sumList (recs.map (fun rec => r.mul (r.ofInt rec.target) (mu rec.word))) =
    r.sumList ((recs.filter (fun rec => rec.target != 0)).map
      (fun rec => r.mul (r.ofInt rec.target) (mu rec.word))) := by
  induction recs with
  | nil => rfl
  | cons rec rest ih =>
      simp only [List.map_cons, List.filter_cons, OrderedCommRing.sumList]
      by_cases hz : (rec.target != 0) = true
      · simp only [hz, ↓reduceIte, List.map_cons, OrderedCommRing.sumList]
        rw [ih]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hzero : rec.target = 0 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
          exact hz
        rw [hzero, r.ofInt_zero, r.zero_mul, r.zero_add, ih]

/-- MASTER UNIVERSAL QUANTUM UPPER-BOUND THEOREM:
    If the exact integer certificate passes:
      1. Positivity of all primary weights `ws` and all DD squares,
      2. Exact cell partition `mergeAll (idRec.cells :: nonIdRecs.map cells) = upperPairsFrom 0 n`,
      3. Exact word-reduction check on all moments,
      4. Exact identity moment equation `2 * evalMoment idRec.cells + 2 * sum(w_dd) = idRec.target`,
      5. Exact non-identity moment equations (verified across parallel shards!),
      6. Exact match of non-zero targets to `betaScaled * 1 - (globalScale / 4) * (4 * I_3322^sym)`,
    then EVERY commuting-operator quantum state `st` in EVERY Hilbert space (C_qc) satisfies:
      `(globalScale / 4) * (4 * omega(I_3322^sym)) <= betaScaled`! -/
theorem master_cqc_upper_bound {R : Type} (r : OrderedCommRing R) (st : QuantumState r)
    (n : Nat) (basis : CTrie NcWord) (ws : List Int) (cols : CTrie (List Int))
    (idRec : MomRecord) (nonIdRecs : List MomRecord)
    (globalScale4 betaScaled : Int)
    (hcolLen : ∀ i, i < n → (CTrie.get 8 i cols).length = ws.length)
    (hws : ws.all (fun w => decide (0 < w)) = true)
    (hdd : nonIdRecs.all (checkDdRecord basis) = true)
    (hidWord : idRec.word = [])
    (hpart : mergeAll (idRec.cells :: nonIdRecs.map (·.cells)) = upperPairsFrom 0 n)
    (hwordsId : checkWordRecord basis idRec = true)
    (hwordsNonId : nonIdRecs.all (checkWordRecord basis) = true)
    (hidEq : 2 * evalMoment ws cols idRec.cells +
             2 * nonIdRecs.foldl (fun acc rec => acc + rec.ddWeight) 0 = idRec.target)
    (hnonIdEq : checkNonIdMomentBatch ws cols nonIdRecs = true)
    (htargetId : idRec.target = betaScaled + 4 * globalScale4)
    (htargetNonId :
      (nonIdRecs.filter (fun rec => rec.target != 0)).map (fun rec => (rec.word, rec.target)) =
      (i3322Scaled4Terms.tail).map (fun (w, c) => (w, -(globalScale4 * c)))) :
    r.le (r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st)) (r.ofInt betaScaled) := by
  have hnonneg := totalSosEval_nonneg st n basis ws cols nonIdRecs hws hdd
  -- Rewrite totalSosEval using primary_sos_eq_upper_sum + mergeAll + ddSum_eq_split
  have htot :
      totalSosEval r st n basis ws cols nonIdRecs =
      r.add (r.ofInt betaScaled)
            (r.neg (r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st))) := by
    unfold totalSosEval
    rw [primary_sos_eq_upper_sum st n basis ws cols hcolLen]
    rw [← hpart, sumList_mergeAll]
    simp only [List.map_cons, List.map_map, OrderedCommRing.sumList]
    rw [cells_sum_eq_evalMoment st basis ws cols idRec hwordsId]
    have hnonIdPrim :
        r.sumList (nonIdRecs.map (fun rec =>
          r.sumList (rec.cells.map (fun p =>
            r.mul (r.ofInt (2 * dot3 ws (CTrie.get 8 p.1 cols) (CTrie.get 8 p.2 cols) 0))
                  (pairMu r st.mu basis p))))) =
        r.sumList (nonIdRecs.map (fun rec =>
          r.mul (r.ofInt (2 * evalMoment ws cols rec.cells)) (st.mu rec.word))) := by
      apply r.sumList_congr
      intro rec hrec
      exact cells_sum_eq_evalMoment st basis ws cols rec (List.all_eq_true.mp hwordsNonId rec hrec)
    change r.add (r.add (r.mul (r.ofInt (2 * evalMoment ws cols idRec.cells)) (st.mu idRec.word))
            (r.sumList (nonIdRecs.map (fun rec =>
              r.sumList (rec.cells.map (fun p =>
                r.mul (r.ofInt (2 * dot3 ws (CTrie.get 8 p.1 cols) (CTrie.get 8 p.2 cols) 0))
                      (pairMu r st.mu basis p))))))) _ = _
    rw [hnonIdPrim, ddSum_eq_split st basis nonIdRecs hdd, hidWord]
    -- Regroup identity terms and non-identity terms
    have hregroup :
        r.add
          (r.add (r.mul (r.ofInt (2 * evalMoment ws cols idRec.cells)) (st.mu []))
                 (r.sumList (nonIdRecs.map (fun rec =>
                   r.mul (r.ofInt (2 * evalMoment ws cols rec.cells)) (st.mu rec.word)))))
          (r.add (r.mul (r.ofInt (2 * nonIdRecs.foldl (fun acc rec => acc + rec.ddWeight) 0)) (st.mu []))
                 (r.sumList (nonIdRecs.map (fun rec =>
                   r.mul (r.ofInt rec.ddSelf) (st.mu rec.word))))) =
        r.add
          (r.mul (r.ofInt idRec.target) (st.mu []))
          (r.sumList (nonIdRecs.map (fun rec =>
            r.mul (r.ofInt rec.target) (st.mu rec.word)))) := by
      have hidCombine :
          r.add (r.mul (r.ofInt (2 * evalMoment ws cols idRec.cells)) (st.mu []))
                (r.mul (r.ofInt (2 * nonIdRecs.foldl (fun acc rec => acc + rec.ddWeight) 0)) (st.mu [])) =
          r.mul (r.ofInt idRec.target) (st.mu []) := by
        rw [← r.right_distrib, ← r.ofInt_add, hidEq]
      have hnonIdCombine :
          r.add
            (r.sumList (nonIdRecs.map (fun rec =>
              r.mul (r.ofInt (2 * evalMoment ws cols rec.cells)) (st.mu rec.word))))
            (r.sumList (nonIdRecs.map (fun rec =>
              r.mul (r.ofInt rec.ddSelf) (st.mu rec.word)))) =
          r.sumList (nonIdRecs.map (fun rec =>
            r.mul (r.ofInt rec.target) (st.mu rec.word))) := by
        rw [← r.sumList_map_add]
        apply r.sumList_congr
        intro rec hrec
        have heq := List.all_eq_true.mp hnonIdEq rec hrec
        simp only [beq_iff_eq] at heq
        rw [← r.right_distrib, ← r.ofInt_add, heq]
      rw [← hidCombine, ← hnonIdCombine]
      -- Commute middle two terms of 4-way sum (a + b) + (c + d) = (a + c) + (b + d)
      calc
        r.add (r.add _ _) (r.add _ _)
            = r.add _ (r.add _ (r.add _ _)) := r.add_assoc _ _ _
        _ = r.add _ (r.add _ (r.add _ _)) := by
              congr 1
              rw [← r.add_assoc, r.add_comm (r.sumList _), r.add_assoc]
        _ = r.add (r.add _ _) (r.add _ _) := (r.add_assoc _ _ _).symm
    rw [hregroup, sumList_filter_nonzero r st.mu nonIdRecs]
    -- Rewrite filtered sum via htargetNonId
    have hfilt :
        r.sumList ((nonIdRecs.filter (fun rec => rec.target != 0)).map
          (fun rec => r.mul (r.ofInt rec.target) (st.mu rec.word))) =
        r.sumList ((i3322Scaled4Terms.tail).map
          (fun (w, c) => r.mul (r.ofInt (-(globalScale4 * c))) (st.mu w))) := by
      have h1 :
          ((nonIdRecs.filter (fun rec => rec.target != 0)).map
            (fun rec => r.mul (r.ofInt rec.target) (st.mu rec.word))) =
          (((nonIdRecs.filter (fun rec => rec.target != 0)).map
            (fun rec => (rec.word, rec.target))).map
            (fun (w, t) => r.mul (r.ofInt t) (st.mu w))) := by
        rw [List.map_map]; rfl
      rw [h1, htargetNonId, List.map_map]
      rfl
    rw [hfilt, htargetId, st.mu_id, r.mul_one, r.ofInt_add]
    -- Now expand evalI3322Scaled4 = (-4)*mu([]) + tail!
    have hi3322 :
        r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st) =
        r.add (r.ofInt (-(4 * globalScale4)))
              (r.sumList ((i3322Scaled4Terms.tail).map
                (fun (w, c) => r.mul (r.ofInt (globalScale4 * c)) (st.mu w)))) := by
      unfold evalI3322Scaled4
      have hcons : i3322Scaled4Terms = ([], -4) :: i3322Scaled4Terms.tail := rfl
      rw [hcons, List.map_cons, OrderedCommRing.sumList, r.left_distrib,
          ← r.mul_assoc, ← r.ofInt_mul, st.mu_id, r.mul_one, r.sumList_mul_left]
      congr 1
      · have hneg4 : globalScale4 * (-4 : Int) = -(4 * globalScale4) := by omega
        rw [hneg4]
      · apply r.sumList_congr
        intro wc _
        rcases wc with ⟨w, c⟩
        rw [← r.mul_assoc, ← r.ofInt_mul]
    rw [hi3322, r.neg_add_distrib, ← r.ofInt_neg, Int.neg_neg, r.add_assoc]
    congr 1
    congr 1
    -- Show sum(-(g*c)*mu(w)) = neg(sum((g*c)*mu(w)))
    have hnegSum : ∀ (ls : List (NcWord × Int)),
        r.sumList (ls.map (fun (w, c) => r.mul (r.ofInt (-(globalScale4 * c))) (st.mu w))) =
        r.neg (r.sumList (ls.map (fun (w, c) => r.mul (r.ofInt (globalScale4 * c)) (st.mu w)))) := by
      intro ls
      induction ls with
      | nil => exact r.neg_zero.symm
      | cons hd tl ih =>
          rcases hd with ⟨w, c⟩
          simp only [List.map_cons, OrderedCommRing.sumList]
          rw [ih, r.ofInt_neg, r.neg_mul, r.neg_add_distrib]
    exact hnegSum i3322Scaled4Terms.tail
  rw [htot] at hnonneg
  exact r.le_of_sub_nonneg hnonneg

/-! ### Shard Assembly Helpers -/

theorem list_all_flatten {α : Type} (p : α → Bool) (xss : List (List α))
    (h : ∀ xs ∈ xss, xs.all p = true) : xss.flatten.all p = true := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
      simp only [List.flatten_cons, List.all_append, Bool.and_eq_true]
      exact ⟨h xs (List.Mem.head _), ih (fun ys hys => h ys (List.Mem.tail _ hys))⟩

theorem checkNonIdMomentBatch_flatten (ws : List Int) (cols : CTrie (List Int))
    (xss : List (List MomRecord))
    (h : ∀ xs ∈ xss, checkNonIdMomentBatch ws cols xs = true) :
    checkNonIdMomentBatch ws cols xss.flatten = true :=
  list_all_flatten _ xss h

theorem foldl_add_shift {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + f x), ih (f x), Int.add_assoc]

theorem foldl_ddWeight_flatten (xss : List (List MomRecord)) :
    xss.flatten.foldl (fun acc r => acc + r.ddWeight) 0 =
    (xss.map (fun xs => xs.foldl (fun acc r => acc + r.ddWeight) 0)).foldl (· + ·) 0 := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
      simp only [List.flatten_cons, List.foldl_append, List.map_cons, List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift (fun r => r.ddWeight) rest.flatten, ih]
      have hshift : ∀ (ns : List Int) (a : Int), ns.foldl (· + ·) a = a + ns.foldl (· + ·) 0 := by
        intro ns
        induction ns with
        | nil => intro a; simp
        | cons n t iht =>
            intro a
            simp only [List.foldl_cons, Int.zero_add]
            rw [iht (a + n), iht n, Int.add_assoc]
      exact (hshift _ _).symm

theorem filter_map_flatten {α β : Type} (p : α → Bool) (f : α → β) (xss : List (List α)) :
    (xss.flatten.filter p).map f = (xss.map (fun xs => (xs.filter p).map f)).flatten := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
      simp only [List.flatten_cons, List.filter_append, List.map_append, List.map_cons, ih]

end I3322
