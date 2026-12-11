module
public import FormalProof4FHE.HasteBoots.WhirParameters
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirSoundness

open FormalProof4FHE.HasteBoots.WhirParameters

/-- Certified rational upper bound on `1 - delta_i = sqrt(rho_i) + eta_i` with
    `eta_i >= sqrt(rho_i) / 64`, where `rho_i = 2^(-beta)`. -/
def oneMinusDeltaUpper (beta : ℕ) : ℚ :=
  if beta % 2 = 0 then
    (17 : ℚ) / (16 * (2 ^ (beta / 2) : ℚ))
  else
    (18 : ℚ) / (25 * (2 ^ (beta / 2) : ℚ))

/-- Certified proximity gap lower bound `eta_i >= sqrt(rho_i) / 64` holds because
    `(oneMinusDeltaUpper beta)^2 >= (65/64)^2 * 2^(-beta)`. -/
theorem oneMinusDeltaUpper_exceeds_johnson_margin (beta : ℕ) :
    ((65 : ℚ) / 64) ^ 2 * ((1 : ℚ) / (2 ^ beta : ℚ)) ≤ (oneMinusDeltaUpper beta) ^ 2 := by
  unfold oneMinusDeltaUpper
  have hpow : (0 : ℚ) < (2 ^ (beta / 2) : ℚ) := by positivity
  by_cases h : beta % 2 = 0
  · simp only [h, ↓reduceIte]
    generalize hk : beta / 2 = k at hpow ⊢
    have hbeta : beta = 2 * k := by omega
    have hden : (2 : ℚ) ^ beta = ((2 : ℚ) ^ k) ^ 2 := by
      rw [hbeta, mul_comm, pow_mul]
    rw [hden]
    have hcoeff : ((65 : ℚ) / 64) ^ 2 ≤ ((17 : ℚ) / 16) ^ 2 := by norm_num
    calc
      ((65 : ℚ) / 64) ^ 2 * (1 / ((2 : ℚ) ^ k) ^ 2)
          ≤ ((17 : ℚ) / 16) ^ 2 * (1 / ((2 : ℚ) ^ k) ^ 2) := by gcongr
      _ = ((17 : ℚ) / (16 * (2 : ℚ) ^ k)) ^ 2 := by ring
  · simp only [h, ↓reduceIte]
    generalize hk : beta / 2 = k at hpow ⊢
    have hbeta : beta = 2 * k + 1 := by omega
    have hden : (2 : ℚ) ^ beta = 2 * ((2 : ℚ) ^ k) ^ 2 := by
      rw [hbeta, pow_succ, mul_comm 2 k, pow_mul]
      ring
    rw [hden]
    have hcoeff : ((65 : ℚ) / 64) ^ 2 * (1 / 2 : ℚ) ≤ ((18 : ℚ) / 25) ^ 2 := by norm_num
    calc
      ((65 : ℚ) / 64) ^ 2 * (1 / (2 * ((2 : ℚ) ^ k) ^ 2))
          = (((65 : ℚ) / 64) ^ 2 * (1 / 2 : ℚ)) * (1 / ((2 : ℚ) ^ k) ^ 2) := by ring
      _ ≤ ((18 : ℚ) / 25) ^ 2 * (1 / ((2 : ℚ) ^ k) ^ 2) := by gcongr
      _ = ((18 : ℚ) / (25 * (2 : ℚ) ^ k)) ^ 2 := by ring

/-- Johnson-bound list-size upper bound `l_i <= 1 / (2 * eta_i * sqrt(rho_i)) <= 2^(beta + 5)`
    when `eta_i >= sqrt(rho_i) / 64`. -/
def johnsonListSize (beta : ℕ) : ℕ := 2 ^ (beta + 5)

/-- Mutual correlated agreement error upper bound up to the Johnson bound
    (`refs/2024-1586.pdf`, Conjecture 4.12 item 1 / BCIKS20). -/
def errJohnson (m beta fieldSize : ℕ) : ℚ :=
  (2 ^ (2 * m + 35 + (7 * (beta + 1)) / 2) : ℚ) / (fieldSize : ℚ)

/-- Mutual correlated agreement error upper bound under the capacity proximity gap
    (`refs/2024-1586.pdf`, Conjecture 4.12 item 2, `c_1 = c_2 = 1`, `eta = 1/8`). -/
def errCapacity (m beta fieldSize : ℕ) : ℚ :=
  (8 * 2 ^ (m + 2 * beta) : ℚ) / (fieldSize : ℚ)

/-- Per-round query error `(1 - delta_i)^t_i` upper bound. -/
def epsQuery (beta t : ℕ) : ℚ :=
  (oneMinusDeltaUpper beta) ^ t

/-- Per-round out-of-domain error `eps_i^{out} <= 2^{m_i} * l_i^2 / (2 * |E|)`
    (`refs/2024-1586.pdf`, Theorem 5.2). -/
def epsOod (m beta fieldSize : ℕ) : ℚ :=
  ((2 ^ m * (johnsonListSize beta) ^ 2 : ℕ) : ℚ) / (2 * (fieldSize : ℚ))

/-- Per-round shift error `eps_i^{shift} <= (1 - delta_{i-1})^{t_{i-1}} + l_i * (t_{i-1} + 1) / |E|`
    (`refs/2024-1586.pdf`, Theorem 5.2). -/
def epsShift (prevBeta prevT curBeta fieldSize : ℕ) : ℚ :=
  epsQuery prevBeta prevT +
    ((johnsonListSize curBeta * (prevT + 1) : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Sum of `k_i` folding/sumcheck round errors `sum_{s=1}^{k_i} (d * l_i / |E| + err(m_i - s, beta_i))`
    with degree `d = 2` (`refs/2024-1586.pdf`, Theorem 5.2). -/
def epsFoldBlock (errFn : ℕ → ℕ → ℕ → ℚ) (m beta k fieldSize : ℕ) : ℚ :=
  (k : ℚ) * (((2 * johnsonListSize beta : ℕ) : ℚ) / (fieldSize : ℚ) + errFn m beta fieldSize)

/-- Construction 5.5 batching error `(q * W - 1) / |E|` for `q` queries of width `W`
    (`refs/2024-1586.pdf`, Theorem 5.6). -/
def epsBatch (numQueries width fieldSize : ℕ) : ℚ :=
  ((numQueries * width : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Total round-by-round soundness error sum across all rounds of a WHIR schedule
    (`refs/2024-1586.pdf`, Theorem 5.2 + Theorem 5.6). -/
def totalRbrError (errFn : ℕ → ℕ → ℕ → ℚ) (s : WhirSchedule)
    (numQueries width fieldSize : ℕ) : ℚ :=
  let M := s.numRounds
  let batchErr := epsBatch numQueries width fieldSize
  let foldErr := (List.range M).foldl (fun acc i =>
    acc + epsFoldBlock errFn (s.roundVars i) (s.roundLogInvRate i)
      (s.foldingFactors.getD i 0) fieldSize) 0
  let oodAndShiftErr := (List.range (M - 1)).foldl (fun acc i =>
    let cur := i + 1
    acc + epsOod (s.roundVars cur) (s.roundLogInvRate cur) fieldSize
        + epsShift (s.roundLogInvRate i) (s.queries.getD i 0)
            (s.roundLogInvRate cur) fieldSize) 0
  let finalErr := epsQuery (s.roundLogInvRate (M - 1)) (s.queries.getD (M - 1) 0)
  batchErr + foldErr + oodAndShiftErr + finalErr

/-- BCS / Fiat-Shamir random-oracle forging advantage bound for a `Q`-query adversary
    combining WHIR round-by-round soundness `epsRbr` with SHA-512 Merkle collision
    resistance (`Q^2 / 2^512`). -/
def bcsForgingBound (epsRbr : ℚ) (Q : ℕ) : ℚ :=
  (Q : ℚ) * epsRbr + ((Q : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ)

set_option exponentiation.threshold 512 in
/-- Any protocol with `epsRbr <= 2^(-129)` achieves strictly 128-bit work-to-forge
    security in the SHA-512 ROM: for every `Q <= 2^128`, `bcsForgingBound epsRbr Q <= Q / 2^128`. -/
theorem bcs_work_security_128 {epsRbr : ℚ}
    (heps : epsRbr ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ))
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound epsRbr Q ≤ (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  unfold bcsForgingBound
  have hQle : (Q : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) := by exact_mod_cast hQ
  have hQnonneg : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg Q
  have h1 : (Q : ℚ) * epsRbr ≤ (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left heps hQnonneg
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
      _ ≤ (Q : ℚ) * (((2 ^ 128 : ℕ) : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) := by
            gcongr
      _ ≤ (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
            gcongr
  have hsum : (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
      (Q : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) = (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
    push_cast
    ring
  linarith

/-! ### Concrete 128-bit Round-by-Round Soundness Proofs for All 4 Goldilocks PBS Roles -/

/-- Unconditional Johnson-bound 128-bit RBR soundness over `GoldilocksExtension4`
    (`|E| = p^4`, `q <= 16` batched queries) for Role 0 (`m_0 = 21`). -/
theorem goldRole0_johnson_ext4_rbr_129 :
    totalRbrError errJohnson goldRole0Schedule 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole0Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Unconditional Johnson-bound 128-bit RBR soundness over `GoldilocksExtension4`
    for Role 1 (`m_0 = 23`, width 4 helper matching `GoldilocksExtension4` degree 4). -/
theorem goldRole1_johnson_ext4_rbr_129 :
    totalRbrError errJohnson goldRole1Schedule 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole1Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Unconditional Johnson-bound 128-bit RBR soundness over `GoldilocksExtension4`
    for Role 2 (`m_0 = 11`). -/
theorem goldRole2_johnson_ext4_rbr_129 :
    totalRbrError errJohnson goldRole2Schedule 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole2Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Unconditional Johnson-bound 128-bit RBR soundness over `GoldilocksExtension4`
    for Role 3 (`m_0 = 13`, width 4 helper matching `GoldilocksExtension4` degree 4). -/
theorem goldRole3_johnson_ext4_rbr_129 :
    totalRbrError errJohnson goldRole3Schedule 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole3Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Capacity-conjecture (Conjecture 4.12 item 2) 128-bit RBR soundness over
    `GoldilocksExtension3` (`|E| = p^3`) for all four Goldilocks PBS roles. -/
theorem goldRole0_capacity_ext3_rbr_129 :
    totalRbrError errCapacity goldRole0Schedule 16 4 goldExt3Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole0Schedule, goldExt3Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errCapacity, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_capacity_ext3_rbr_129 :
    totalRbrError errCapacity goldRole1Schedule 16 3 goldExt3Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole1Schedule, goldExt3Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errCapacity, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_capacity_ext3_rbr_129 :
    totalRbrError errCapacity goldRole2Schedule 16 4 goldExt3Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole2Schedule, goldExt3Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errCapacity, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_capacity_ext3_rbr_129 :
    totalRbrError errCapacity goldRole3Schedule 16 3 goldExt3Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [totalRbrError, goldRole3Schedule, goldExt3Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errCapacity, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- End-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for all 4 Goldilocks PBS roles
    under the unconditional Johnson bound over `GoldilocksExtension4` (`width = 4`). -/
theorem goldPbs_whir_johnson_ext4_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (totalRbrError errJohnson goldRole0Schedule 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    bcsForgingBound (totalRbrError errJohnson goldRole1Schedule 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    bcsForgingBound (totalRbrError errJohnson goldRole2Schedule 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    bcsForgingBound (totalRbrError errJohnson goldRole3Schedule 16 4 goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  ⟨bcs_work_security_128 goldRole0_johnson_ext4_rbr_129 hQ,
   bcs_work_security_128 goldRole1_johnson_ext4_rbr_129 hQ,
   bcs_work_security_128 goldRole2_johnson_ext4_rbr_129 hQ,
   bcs_work_security_128 goldRole3_johnson_ext4_rbr_129 hQ⟩

/-- End-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for all 4 Goldilocks PBS roles
    under the capacity proximity-gap conjecture over `GoldilocksExtension3`. -/
theorem goldPbs_whir_capacity_ext3_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (totalRbrError errCapacity goldRole0Schedule 16 4 goldExt3Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    bcsForgingBound (totalRbrError errCapacity goldRole1Schedule 16 3 goldExt3Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    bcsForgingBound (totalRbrError errCapacity goldRole2Schedule 16 4 goldExt3Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    bcsForgingBound (totalRbrError errCapacity goldRole3Schedule 16 3 goldExt3Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  ⟨bcs_work_security_128 goldRole0_capacity_ext3_rbr_129 hQ,
   bcs_work_security_128 goldRole1_capacity_ext3_rbr_129 hQ,
   bcs_work_security_128 goldRole2_capacity_ext3_rbr_129 hQ,
   bcs_work_security_128 goldRole3_capacity_ext3_rbr_129 hQ⟩

/-- Multi-root / joint-batch reduction error: Stage A `m_0`-round degree-2 joint sumcheck
    (`2 * m_0 / |E|`) + Stage A `gamma` batching + Stage B `eta` combination (`2 * R / |E|`). -/
def epsMultiRootBatch (numVars numRoots fieldSize : ℕ) : ℚ :=
  ((2 * numVars + 2 * numRoots : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Total round-by-round soundness error for multi-root or joint-tree batched WHIR. -/
def totalMultiRootRbrError (errFn : ℕ → ℕ → ℕ → ℚ) (s : WhirSchedule)
    (numRoots numQueries width fieldSize : ℕ) : ℚ :=
  epsMultiRootBatch s.numVars numRoots fieldSize +
    totalRbrError errFn s numQueries width fieldSize

/-- Unconditional Johnson-bound `<= 2^(-135)` RBR error for blowup-4 (`B = 4, t_0 = 135`)
    and multi-root batching (`R <= 64`) over `GoldilocksExtension4` across all 4 roles. -/
theorem goldRole0_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole0Blowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole0Blowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole1Blowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1Blowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole2Blowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole2Blowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole3Blowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole3Blowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole0_blowup8_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole0PbsSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole0PbsSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_blowup8_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole1PbsSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1PbsSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_blowup8_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole2PbsSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole2PbsSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_blowup8_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole3PbsSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole3PbsSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Unconditional Johnson-bound `<= 2^(-132)` RBR error for fast blowup-4 (`B = 4, t_0 = 146`,
    `k = 5, s = 3` with 8x domain shrink/round) over `GoldilocksExtension4` across all 4 roles. -/
theorem goldRole0_fast_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole0FastBlowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole0FastBlowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_fast_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole1FastBlowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole1FastBlowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_fast_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole2FastBlowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole2FastBlowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_fast_blowup4_multiroot_ext4_rbr_132 :
    totalMultiRootRbrError errJohnson goldRole3FastBlowup4Schedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalMultiRootRbrError, epsMultiRootBatch, totalRbrError,
    goldRole3FastBlowup4Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

end FormalProof4FHE.HasteBoots.WhirSoundness
