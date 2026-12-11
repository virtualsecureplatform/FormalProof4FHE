module
public import FormalProof4FHE.HasteBoots.WhirParameters
public import FormalProof4FHE.HasteBoots.WhirSoundness
public import FormalProof4FHE.HasteBoots.WhirPbsSoundness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirVcvio

open FormalProof4FHE.HasteBoots.WhirParameters
open FormalProof4FHE.HasteBoots.WhirSoundness
open FormalProof4FHE.HasteBoots.WhirPbsSoundness

/-! ### 1. Round-by-Round State-Function Soundness Composition (Theorem 5.2 / VCVio style) -/

/-- Abstract round-by-round soundness transition bound over `n` interactive rounds. -/
structure RbrTraceBound (n : ℕ) where
  /-- Probability that the state function already holds after `i` rounds (`i = 0..n`). -/
  prob : Fin (n + 1) → ℚ
  /-- Per-round state-flip error bound `eps i` for round `i`. -/
  eps : Fin n → ℚ
  /-- Initial instance is outside the language: `State(empty) = 0`. -/
  init_zero : prob 0 = 0
  /-- Round-by-round step: `Pr[State(tr_{i+1}) = 1] <= Pr[State(tr_i) = 1] + eps i`. -/
  step_le : ∀ i : Fin n, prob i.succ ≤ prob i.castSucc + eps i

/-- Inductive round-by-round soundness theorem: the final acceptance probability
    is bounded by the sum of all per-round state-flip errors. -/
theorem rbr_final_prob_le_sum : ∀ {n : ℕ} (b : RbrTraceBound n),
    b.prob (Fin.last n) ≤ ∑ i : Fin n, b.eps i
  | 0, b => by
      simp [b.init_zero]
  | n + 1, b => by
      let bPrev : RbrTraceBound n :=
        { prob := fun j => b.prob j.castSucc
          eps := fun j => b.eps j.castSucc
          init_zero := b.init_zero
          step_le := fun j => b.step_le j.castSucc }
      have ih : b.prob (Fin.last n).castSucc ≤ ∑ i : Fin n, b.eps i.castSucc :=
        rbr_final_prob_le_sum bPrev
      have hlast : b.prob (Fin.last (n + 1)) ≤
          b.prob (Fin.last n).castSucc + b.eps (Fin.last n) :=
        b.step_le (Fin.last n)
      rw [Fin.sum_univ_castSucc]
      linarith

/-! ### 2. Fiat-Shamir PoW Grinding Soundness (`refs/2024-1586.pdf` §7) -/

/-- BCS / Fiat-Shamir forging advantage with `powBits` bits of Proof-of-Work grinding
    before coset queries: a `Q`-query ROM adversary gets at most `Q / 2^powBits`
    valid grinding attempts in expectation. -/
def bcsForgingBoundWithPow (epsRbr : ℚ) (powBits Q : ℕ) : ℚ :=
  ((Q : ℚ) / ((2 ^ powBits : ℕ) : ℚ)) * epsRbr + ((Q : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ)

set_option exponentiation.threshold 512 in
/-- With `powBits = 16` bits of PoW grinding, any protocol with `epsRbr <= 2^(-113)`
    achieves strict 128-bit work-to-forge security (`bcsForgingBoundWithPow <= Q / 2^128`). -/
theorem pow16_work_security_128 {epsRbr : ℚ}
    (heps : epsRbr ≤ (1 : ℚ) / ((2 ^ 113 : ℕ) : ℚ))
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBoundWithPow epsRbr 16 Q ≤ (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  unfold bcsForgingBoundWithPow
  have hQle : (Q : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) := by exact_mod_cast hQ
  have hQnonneg : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg Q
  have h1 : ((Q : ℚ) / ((2 ^ 16 : ℕ) : ℚ)) * epsRbr ≤
      (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
    have hdiv_nonneg : (0 : ℚ) ≤ (Q : ℚ) / ((2 ^ 16 : ℕ) : ℚ) := by positivity
    calc
      ((Q : ℚ) / ((2 ^ 16 : ℕ) : ℚ)) * epsRbr
          ≤ ((Q : ℚ) / ((2 ^ 16 : ℕ) : ℚ)) * ((1 : ℚ) / ((2 ^ 113 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left heps hdiv_nonneg
      _ = (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
            push_cast
            ring
  have h2 : ((Q : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ) ≤
      (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
    have hpow : ((2 ^ 128 : ℕ) : ℚ) / ((2 ^ 512 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hnat : 2 ^ 128 * 2 ^ 129 ≤ 2 ^ 512 := by
        have ha : 2 ^ 128 ≤ 2 ^ 256 := Nat.pow_le_pow_right Nat.zero_lt_two (by decide)
        have hb : 2 ^ 129 ≤ 2 ^ 256 := Nat.pow_le_pow_right Nat.zero_lt_two (by decide)
        calc
          2 ^ 128 * 2 ^ 129 ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul ha hb
          _ = 2 ^ 512 := (Nat.pow_add 2 256 256).symm
      exact_mod_cast hnat
    calc
      ((Q : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ)
          = (Q : ℚ) * ((Q : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) := by ring
      _ ≤ (Q : ℚ) * (((2 ^ 128 : ℕ) : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) := by gcongr
      _ ≤ (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by gcongr
  have hsum : (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
      (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) = (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
    push_cast
    ring
  linarith

/-- 16-bit PoW-accelerated Role 1 (`m_0 = 23`, `B = 8`, `t_0 = 80`, 13% fewer queries). -/
def goldRole1Pow16Schedule : WhirSchedule :=
  { numVars := 23
    logBlowup := 3
    foldingFactors := [4, 4, 4, 4, 3]
    queries := [80, 40, 27, 20, 16]
    finalVars := 4 }

theorem goldRole1Pow16_queries_match : goldRole1Pow16Schedule.QueriesMatchSchedule 80 := by
  intro i hi
  simp only [goldRole1Pow16Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1Pow16_rbr_113 :
    totalMultiRootRbrError errJohnson goldRole1Pow16Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 113 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1Pow16Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- 16-bit PoW grinding + `t_0 = 80` achieves strict 128-bit work-to-forge security. -/
theorem whir_pow16_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBoundWithPow
      (totalMultiRootRbrError errJohnson goldRole1Pow16Schedule 64 16 4 goldExt4Size) 16 Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  pow16_work_security_128 goldRole1Pow16_rbr_113 hQ

/-! ### 3. Fragmented WHIR (`refs/2025-1354.pdf` Shred-to-Shine + WHIR) Soundness -/

/-- Fragmented WHIR schedule splitting `m_0 = 23` into `R = 32` cache-resident
    fragments of `m_frag = 18` (`2^18` elements each, 32x smaller FFT). -/
def goldRole1FragmentedSchedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 3
    foldingFactors := [4, 4, 4, 2]
    queries := [92, 46, 31, 23]
    finalVars := 4 }

theorem goldRole1Fragmented_valid : goldRole1FragmentedSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole1FragmentedSchedule
  decide

theorem goldRole1Fragmented_rbr_129 :
    totalMultiRootRbrError errJohnson goldRole1FragmentedSchedule 32 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1FragmentedSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem fragmented_whir_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound
      (totalMultiRootRbrError errJohnson goldRole1FragmentedSchedule 32 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 goldRole1Fragmented_rbr_129 hQ

/-! ### 4. Zero-Knowledge Masked WHIR Soundness -/

/-- ZK-masked Role 1 schedule (`m_zk = m_0 + 1 = 24`, 2-root masked batching). -/
def goldRole1ZkSchedule : WhirSchedule :=
  { numVars := 24
    logBlowup := 3
    foldingFactors := [4, 4, 4, 4, 4]
    queries := [92, 46, 31, 23, 19]
    finalVars := 4 }

theorem goldRole1Zk_rbr_129 :
    totalMultiRootRbrError errJohnson goldRole1ZkSchedule 2 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1ZkSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem zk_whir_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound
      (totalMultiRootRbrError errJohnson goldRole1ZkSchedule 2 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 goldRole1Zk_rbr_129 hQ

/-! ### 5. Relaxed Modular WHIR PCS (`refs/2026-347.pdf`) Soundness -/

/-- Exact integer modular soundness: if `reconstructed = q * M + r` with `r < M`,
    then `reconstructed % M = r`. -/
theorem mod_whir_remainder_sound (reconstructed q M r : ℕ)
    (hr : r < M) (heq : reconstructed = q * M + r) :
    reconstructed % M = r := by
  rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

/-- 4-limb (64-bit TFHE integer) Relaxed Modular WHIR PCS achieves strict 128-bit
    work-to-forge soundness over `GoldilocksExtension4` via `JointBatchProof`. -/
theorem mod_whir_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound
      (totalMultiRootRbrError errJohnson goldRole1PbsSchedule 4 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  apply bcs_work_security_128 _ hQ
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1PbsSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

end FormalProof4FHE.HasteBoots.WhirVcvio
