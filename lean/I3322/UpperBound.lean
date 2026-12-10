import I3322.UpperData
import I3322.UpperShards.Shard00
import I3322.UpperShards.Shard01
import I3322.UpperShards.Shard02
import I3322.UpperShards.Shard03
import I3322.UpperShards.Shard04
import I3322.UpperShards.Shard05
import I3322.UpperShards.Shard06
import I3322.UpperShards.Shard07
import I3322.UpperShards.Shard08
import I3322.UpperShards.Shard09
import I3322.UpperShards.Shard10
import I3322.UpperShards.Shard11
import I3322.UpperShards.Shard12
import I3322.UpperShards.Shard13
import I3322.UpperShards.Shard14
import I3322.UpperShards.Shard15
import I3322.UpperShards.Shard16
import I3322.UpperShards.Shard17
import I3322.UpperShards.Shard18
import I3322.UpperShards.Shard19

/-!
  Assembly of All 20 Pure-Kernel Full NPA Level 4 Shards into the Universal
  Commuting-Operator (C_qc) Quantum Upper Bound for I_3322.

  Zero external dependencies, zero sorry, zero native_decide.
-/

namespace I3322

def betaHiDecNum : Int := 2508753845157764
def betaHiDecDen : Int := 10000000000000000

def allShards : List (List MomRecord) :=
  [shardRecs_00, shardRecs_01, shardRecs_02, shardRecs_03, shardRecs_04, shardRecs_05, shardRecs_06, shardRecs_07, shardRecs_08, shardRecs_09, shardRecs_10, shardRecs_11, shardRecs_12, shardRecs_13, shardRecs_14, shardRecs_15, shardRecs_16, shardRecs_17, shardRecs_18, shardRecs_19]

def allNonIdRecs : List MomRecord :=
  allShards.flatten

theorem allNonId_mom_ok : checkNonIdMomentBatch primWeights colsTrie allNonIdRecs = true := by
  apply checkNonIdMomentBatch_flatten
  intro xs hxs
  simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | hxs; · exact shard_mom_ok_00
  rcases hxs with rfl | hxs; · exact shard_mom_ok_01
  rcases hxs with rfl | hxs; · exact shard_mom_ok_02
  rcases hxs with rfl | hxs; · exact shard_mom_ok_03
  rcases hxs with rfl | hxs; · exact shard_mom_ok_04
  rcases hxs with rfl | hxs; · exact shard_mom_ok_05
  rcases hxs with rfl | hxs; · exact shard_mom_ok_06
  rcases hxs with rfl | hxs; · exact shard_mom_ok_07
  rcases hxs with rfl | hxs; · exact shard_mom_ok_08
  rcases hxs with rfl | hxs; · exact shard_mom_ok_09
  rcases hxs with rfl | hxs; · exact shard_mom_ok_10
  rcases hxs with rfl | hxs; · exact shard_mom_ok_11
  rcases hxs with rfl | hxs; · exact shard_mom_ok_12
  rcases hxs with rfl | hxs; · exact shard_mom_ok_13
  rcases hxs with rfl | hxs; · exact shard_mom_ok_14
  rcases hxs with rfl | hxs; · exact shard_mom_ok_15
  rcases hxs with rfl | hxs; · exact shard_mom_ok_16
  rcases hxs with rfl | hxs; · exact shard_mom_ok_17
  rcases hxs with rfl | hxs; · exact shard_mom_ok_18
  subst hxs; exact shard_mom_ok_19

theorem allNonId_words_ok : allNonIdRecs.all (checkWordRecord basisTrie) = true := by
  apply list_all_flatten
  intro xs hxs
  simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | hxs; · exact shard_words_ok_00
  rcases hxs with rfl | hxs; · exact shard_words_ok_01
  rcases hxs with rfl | hxs; · exact shard_words_ok_02
  rcases hxs with rfl | hxs; · exact shard_words_ok_03
  rcases hxs with rfl | hxs; · exact shard_words_ok_04
  rcases hxs with rfl | hxs; · exact shard_words_ok_05
  rcases hxs with rfl | hxs; · exact shard_words_ok_06
  rcases hxs with rfl | hxs; · exact shard_words_ok_07
  rcases hxs with rfl | hxs; · exact shard_words_ok_08
  rcases hxs with rfl | hxs; · exact shard_words_ok_09
  rcases hxs with rfl | hxs; · exact shard_words_ok_10
  rcases hxs with rfl | hxs; · exact shard_words_ok_11
  rcases hxs with rfl | hxs; · exact shard_words_ok_12
  rcases hxs with rfl | hxs; · exact shard_words_ok_13
  rcases hxs with rfl | hxs; · exact shard_words_ok_14
  rcases hxs with rfl | hxs; · exact shard_words_ok_15
  rcases hxs with rfl | hxs; · exact shard_words_ok_16
  rcases hxs with rfl | hxs; · exact shard_words_ok_17
  rcases hxs with rfl | hxs; · exact shard_words_ok_18
  subst hxs; exact shard_words_ok_19

theorem allNonId_dd_ok : allNonIdRecs.all (checkDdRecord basisTrie) = true := by
  apply list_all_flatten
  intro xs hxs
  simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | hxs; · exact shard_dd_ok_00
  rcases hxs with rfl | hxs; · exact shard_dd_ok_01
  rcases hxs with rfl | hxs; · exact shard_dd_ok_02
  rcases hxs with rfl | hxs; · exact shard_dd_ok_03
  rcases hxs with rfl | hxs; · exact shard_dd_ok_04
  rcases hxs with rfl | hxs; · exact shard_dd_ok_05
  rcases hxs with rfl | hxs; · exact shard_dd_ok_06
  rcases hxs with rfl | hxs; · exact shard_dd_ok_07
  rcases hxs with rfl | hxs; · exact shard_dd_ok_08
  rcases hxs with rfl | hxs; · exact shard_dd_ok_09
  rcases hxs with rfl | hxs; · exact shard_dd_ok_10
  rcases hxs with rfl | hxs; · exact shard_dd_ok_11
  rcases hxs with rfl | hxs; · exact shard_dd_ok_12
  rcases hxs with rfl | hxs; · exact shard_dd_ok_13
  rcases hxs with rfl | hxs; · exact shard_dd_ok_14
  rcases hxs with rfl | hxs; · exact shard_dd_ok_15
  rcases hxs with rfl | hxs; · exact shard_dd_ok_16
  rcases hxs with rfl | hxs; · exact shard_dd_ok_17
  rcases hxs with rfl | hxs; · exact shard_dd_ok_18
  subst hxs; exact shard_dd_ok_19

theorem allNonId_ddWeight_eq :
    allNonIdRecs.foldl (fun acc r => acc + r.ddWeight) 0 = 44177975200971182019968080384032 := by
  unfold allNonIdRecs
  rw [foldl_ddWeight_flatten]
  simp only [allShards, List.map_cons, List.map_nil,
             shard_ddWeight_00, shard_ddWeight_01, shard_ddWeight_02, shard_ddWeight_03, shard_ddWeight_04, shard_ddWeight_05, shard_ddWeight_06, shard_ddWeight_07, shard_ddWeight_08, shard_ddWeight_09, shard_ddWeight_10, shard_ddWeight_11, shard_ddWeight_12, shard_ddWeight_13, shard_ddWeight_14, shard_ddWeight_15, shard_ddWeight_16, shard_ddWeight_17, shard_ddWeight_18, shard_ddWeight_19]
  decide +kernel

theorem idRec_mom_ok :
    2 * evalMoment primWeights colsTrie idRec.cells +
    2 * allNonIdRecs.foldl (fun acc r => acc + r.ddWeight) 0 = idRec.target := by
  rw [allNonId_ddWeight_eq]
  decide +kernel

theorem allNonId_target_eq :
    (allNonIdRecs.filter (fun r => r.target != 0)).map (fun r => (r.word, r.target)) =
    (i3322Scaled4Terms.tail).map (fun (w, c) => (w, -(globalScale4 * c))) := by
  unfold allNonIdRecs
  rw [filter_map_flatten]
  simp only [allShards, List.map_cons, List.map_nil,
             shard_nonzero_00, shard_nonzero_01, shard_nonzero_02, shard_nonzero_03, shard_nonzero_04, shard_nonzero_05, shard_nonzero_06, shard_nonzero_07, shard_nonzero_08, shard_nonzero_09, shard_nonzero_10, shard_nonzero_11, shard_nonzero_12, shard_nonzero_13, shard_nonzero_14, shard_nonzero_15, shard_nonzero_16, shard_nonzero_17, shard_nonzero_18, shard_nonzero_19]
  decide +kernel

/-- Exact partition of all 29,890 upper-triangular pairs (i <= j < 244) across the 4,492 moments. -/
theorem all_cells_partition_ok :
    mergeAll (idRec.cells :: allNonIdRecs.map (·.cells)) = upperPairsFrom 0 npaDim := by
  decide +kernel

/-- MASTER UNIVERSAL COMMUTING-OPERATOR (C_qc) UPPER BOUND FOR I_3322:
    For EVERY ordered commutative ring R (e.g. R = Real) and EVERY commuting-operator
    quantum state `st` in ANY finite- or infinite-dimensional Hilbert space:
      `globalScale4 * (4 * omega(I_3322^sym)) <= betaScaled`
    i.e., `omega(I_3322^sym) <= betaHiNum / betaHiDen = 0.2508753845157763...`! -/
theorem i3322_cqc_upper_bound {R : Type} (r : OrderedCommRing R) (st : QuantumState r) :
    r.le (r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st)) (r.ofInt betaScaled) :=
  master_cqc_upper_bound r st npaDim basisTrie primWeights colsTrie idRec allNonIdRecs
    globalScale4 betaScaled colsTrie_len primWeights_pos allNonId_dd_ok idRec_word_eq
    all_cells_partition_ok idRec_words_ok allNonId_words_ok idRec_mom_ok allNonId_mom_ok
    idRec_target_eq allNonId_target_eq

/-- Exact decimal corollary: `omega(I_3322^sym) <= 2508753845157764 / 10^16`
    (valid in every finite- or infinite-dimensional Hilbert space in C_qc). -/
theorem i3322_cqc_upper_bound_decimal {R : Type} (r : OrderedCommRing R) (st : QuantumState r) :
    r.le (r.mul (r.ofInt (globalScale4 * betaHiDecDen)) (evalI3322Scaled4 r st))
         (r.ofInt (4 * betaHiDecNum * globalScale4)) := by
  have h := i3322_cqc_upper_bound r st
  have hdecNonneg : r.le r.zero (r.ofInt betaHiDecDen) := r.ofInt_nonneg (by decide)
  have hsub : r.le r.zero (r.add (r.ofInt betaScaled) (r.neg (r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st)))) := by
    have h1 := r.add_le_add_left _ _ (r.neg (r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st))) h
    rw [r.neg_add, r.add_comm] at h1
    exact h1
  have hmul := r.mul_nonneg _ _ hdecNonneg hsub
  rw [r.left_distrib, r.mul_neg, ← r.ofInt_mul, ← r.mul_assoc, ← r.ofInt_mul, Int.mul_comm betaHiDecDen globalScale4] at hmul
  have hle1 := r.le_of_sub_nonneg hmul
  have hle2 : r.le (r.ofInt (betaHiDecDen * betaScaled)) (r.ofInt (4 * betaHiDecNum * globalScale4)) := by
    have hd : 0 ≤ 4 * betaHiDecNum * globalScale4 - betaHiDecDen * betaScaled := by decide
    have hnn := r.ofInt_nonneg hd
    have heq : 4 * betaHiDecNum * globalScale4 - betaHiDecDen * betaScaled =
               4 * betaHiDecNum * globalScale4 + -(betaHiDecDen * betaScaled) := Int.sub_eq_add_neg
    rw [heq, r.ofInt_add, r.ofInt_neg] at hnn
    exact r.le_of_sub_nonneg hnn
  exact r.le_trans _ _ _ hle1 hle2

end I3322
