import I3322.LowerBound
import I3322.UpperBound

/-!
  Master Two-Sided Pure-Kernel Quantum Sandwich Theorem for the I_3322 Bell Inequality.

  Encloses the finite-dimensional quantum supremum beta_Q(I_3322) and
  commuting-operator supremum beta_{C_qc}(I_3322) in an interval with 11 shared decimal places under truncation:

    0.2508753845139523 <= beta_Q(I_3322) <= beta_{C_qc}(I_3322) <= 0.2508753845157764

  with certified sandwich width < 1.825 * 10^(-12).

  Zero external dependencies, zero Mathlib, zero sorry, zero native_decide.
-/

namespace I3322

/-- Exact sandwich width bound: beta_hi - beta_lo < 1825 / 10^15 = 1.825 * 10^(-12). -/
theorem i3322_sandwich_width :
    (betaHiNum * betaLoDen - betaLoNum * betaHiDen) * 1000000000000000 <
    1825 * (betaHiDen * betaLoDen) := by
  decide +kernel

/-- Exact strict ordering: beta_lo < beta_hi (non-empty certified interval). -/
theorem i3322_bounds_consistent :
    betaLoNum * betaHiDen < betaHiNum * betaLoDen := by
  decide +kernel

/-- MASTER TWO-SIDED QUANTUM SANDWICH THEOREM FOR I_3322:
    1. Lower bound: there exists an explicit d = 501 bipartite real-symmetric quantum
       strategy S in Q^501 ⊗ Q^501 (A_x^T = A_x, A_x^2 = I_501, B_y = A_y) whose
       quantum expectation satisfies `omega_S(I_3322^sym) >= 2508753845139523 / 10^16`.
    2. Upper bound: for EVERY ordered commutative ring R and EVERY commuting-operator
       quantum state `st` in ANY finite- or infinite-dimensional Hilbert space (C_qc),
       `omega(I_3322^sym) <= betaHiNum / betaHiDen = 0.2508753845157763...`.
    3. Gap bound: `beta_hi - beta_lo < 1.825 * 10^(-12)`. -/
theorem i3322_quantum_sandwich :
    (∃ (S : FiniteQuantumStrategy 501),
      RatQ.le (RatQ.ofInt (4 * betaLoNum))
        (RatQ.mul (RatQ.ofInt betaLoDen) (evalI3322Scaled4 RatQ.ratRing S.toQuantumState))) ∧
    (∀ (R : Type) (r : OrderedCommRing R) (st : QuantumState r),
      r.le (r.mul (r.ofInt globalScale4) (evalI3322Scaled4 r st)) (r.ofInt betaScaled)) ∧
    ((betaHiNum * betaLoDen - betaLoNum * betaHiDen) * 1000000000000000 <
      1825 * (betaHiDen * betaLoDen)) :=
  ⟨⟨witnessStrategy, i3322_lower_bound⟩,
   fun _ r st => i3322_cqc_upper_bound r st,
   i3322_sandwich_width⟩

end I3322
