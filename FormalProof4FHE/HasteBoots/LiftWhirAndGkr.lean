module
public import FormalProof4FHE.HasteBoots.WhirParameters
public import FormalProof4FHE.HasteBoots.WhirSoundness
public import FormalProof4FHE.HasteBoots.WhirPbsSoundness
public import FormalProof4FHE.HasteBoots.WhirRomSecurity
public import FormalProof4FHE.HasteBoots.WhirZkAndMachine
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormalProof4FHE.HasteBoots.LiftWhirAndGkr

open MeasureTheory ProbabilityTheory
open FormalProof4FHE.HasteBoots.InputIndexedOracle
open FormalProof4FHE.HasteBoots.WhirParameters
open FormalProof4FHE.HasteBoots.WhirSoundness
open FormalProof4FHE.HasteBoots.WhirPbsSoundness
open FormalProof4FHE.HasteBoots.WhirRomSecurity
open FormalProof4FHE.HasteBoots.WhirZkAndMachine

/-! ### 1. LiftWHIR (`refs/2026-1561.pdf`, Section 3.1 & Appendix A) Schedules & Soundness -/

/-- LiftWHIR Role 0 (`logical_vars = 19, width = 4` -> `total_vars = 21`, `m = 16` rows,
    `row_vars = 17`, `blowup = 4`, `k_0 = 3`, `k_{i>=1} = 5`, `t_0 = 146`). -/
def goldRole0LiftSchedule : WhirSchedule :=
  { numVars := 17
    logBlowup := 2
    foldingFactors := [3, 5, 5]
    domainShifts := [1, 3, 3]
    queries := [146, 73, 49]
    finalVars := 4 }

/-- LiftWHIR Role 1 (`logical_vars = 21, width = 4` -> `total_vars = 23`, `m = 16` rows,
    `row_vars = 19`, `blowup = 4`, `k_0 = 3`, `k_{i>=1} = 5`, `t_0 = 146`). -/
def goldRole1LiftSchedule : WhirSchedule :=
  { numVars := 19
    logBlowup := 2
    foldingFactors := [3, 5, 5, 2]
    domainShifts := [1, 3, 3, 1]
    queries := [146, 73, 49, 37]
    finalVars := 4 }

theorem goldRole0Lift_valid : goldRole0LiftSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole0LiftSchedule
  decide

theorem goldRole1Lift_valid : goldRole1LiftSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole1LiftSchedule
  decide

theorem goldRole0Lift_queries_match : goldRole0LiftSchedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole0LiftSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1Lift_queries_match : goldRole1LiftSchedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole1LiftSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

/-- DEEP out-of-domain root-counting error (`refs/2026-1561.pdf`, Lemma 2.5):
    `B*(B-1)/2 * (k - 1) / (|E| - |L|) <= 2^{rowVars} * B^2 / |E|` whenever `|L| <= |E| / 2`. -/
def epsLiftDeep (rowVars beta fieldSize : ℕ) : ℚ :=
  ((2 ^ rowVars * (johnsonListSize beta) ^ 2 : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Check that `|L| = 2^{rowVars + beta} <= |E| / 2` for all native GoldilocksExtension4 roles. -/
theorem lift_deep_domain_le_half_ext4 (rowVars beta : ℕ) (h : rowVars + beta ≤ 30) :
    2 * 2 ^ (rowVars + beta) ≤ goldExt4Size := by
  have h1 : 2 ^ (rowVars + beta) ≤ 2 ^ 30 := Nat.pow_le_pow_right Nat.zero_lt_two h
  have h2 : 2 * 2 ^ 30 ≤ goldExt4Size := by
    unfold goldExt4Size goldilocksPrime
    norm_num
  omega

/-- LiftWHIR interleaved row-folding + two-constraint batching error
    (`refs/2026-1561.pdf`, Lemma A.5 & Appendix A/B, unconditional Johnson bound):
    mutual correlated agreement `errJohnson(rowVars, beta_0, |E|)` for folding `numRows` rows,
    plus DEEP/eval batching `(numRows + 2) / |E|`. -/
def epsLiftRowFold (numRows rowVars beta fieldSize : ℕ) : ℚ :=
  errJohnson rowVars beta fieldSize + ((numRows + 2 : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Total round-by-round soundness error for LiftWHIR (`refs/2026-1561.pdf`, Theorem A.6):
    interleaved row correlated agreement + DEEP binding + inner WHIR RBR error. -/
def totalLiftWhirRbrError (s : WhirSchedule) (numRows numQueries width fieldSize : ℕ) : ℚ :=
  epsLiftRowFold numRows s.numVars s.logBlowup fieldSize +
    epsLiftDeep s.numVars s.logBlowup fieldSize +
    totalRbrError errJohnson s numQueries width fieldSize

theorem goldRole0_lift_blowup4_rbr_132 :
    totalLiftWhirRbrError goldRole0LiftSchedule 16 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalLiftWhirRbrError, epsLiftRowFold, epsLiftDeep, totalRbrError,
    goldRole0LiftSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_lift_blowup4_rbr_132 :
    totalLiftWhirRbrError goldRole1LiftSchedule 16 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalLiftWhirRbrError, epsLiftRowFold, epsLiftDeep, totalRbrError,
    goldRole1LiftSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-! ### 2. LogUp-GKR (`refs/2023-1284.pdf`, Proposition 1) Exact Soundness -/

/-- Exact Papini-Haböck LogUp-GKR soundness error (`refs/2023-1284.pdf`, Proposition 1):
    `eps_GKR <= n * (3 * n + 1) / (2 * |E|)`. -/
def epsLogUpGkrSingle (n fieldSize : ℕ) : ℚ :=
  ((n * (3 * n + 1) : ℕ) : ℚ) / (2 * (fieldSize : ℚ))

/-- Batched LogUp-GKR soundness error across `numRequests` lookup trees sharing one terminal
    point `r_n`: Proposition 1 GKR error + per-layer random batching (`2 * n * numRequests / |E|`)
    + denominator non-vanishing (`numRequests * 2^n / |E|`) + tuple compression (`4 * numRequests / |E|`). -/
def epsLogUpGkrBatched (n numRequests fieldSize : ℕ) : ℚ :=
  epsLogUpGkrSingle n fieldSize +
    ((2 * n * numRequests + numRequests * 2 ^ n + 4 * numRequests : ℕ) : ℚ) / (fieldSize : ℚ)

theorem logUpGkr_main_ext4_le :
    epsLogUpGkrBatched 21 16 goldExt4Size ≤ (1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ) := by
  unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt4Size goldilocksPrime
  norm_num

theorem logUpGkr_ks_ext4_le :
    epsLogUpGkrBatched 13 16 goldExt4Size ≤ (1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ) := by
  unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt4Size goldilocksPrime
  norm_num

/-! ### 3. End-to-End Protocol-13 (`LiftWHIR + LogUp-GKR`) 128-bit SHA-512 ROM Security -/

/-- Total end-to-end Protocol-13 RBR soundness error combining Protocol-12 algebraic PIOP,
    batched LogUp-GKR (both main decomposition `n = 21` and key-switch `n = 13`),
    LiftWHIR on Roles 0 and 1 (`m = 16`), and fast WHIR on Roles 2 and 3. -/
def liftWhirGkrPbsTotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    totalLiftWhirRbrError goldRole0LiftSchedule 16 16 4 fieldSize +
    totalLiftWhirRbrError goldRole1LiftSchedule 16 16 4 fieldSize +
    totalMultiRootRbrError errJohnson goldRole2FastBlowup4Schedule 64 16 4 fieldSize +
    totalMultiRootRbrError errJohnson goldRole3FastBlowup4Schedule 64 16 4 fieldSize

theorem liftWhirGkrPbs_total_rbr_129 :
    liftWhirGkrPbsTotalRbrError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold liftWhirGkrPbsTotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have hgkr1 := logUpGkr_main_ext4_le
  have hgkr2 := logUpGkr_ks_ext4_le
  have h0 := goldRole0_lift_blowup4_rbr_132
  have h1 := goldRole1_lift_blowup4_rbr_132
  have h2 := goldRole2_fast_blowup4_multiroot_ext4_rbr_132
  have h3 := goldRole3_fast_blowup4_multiroot_ext4_rbr_132
  have hsum :
      (5 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

/-- End-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for Protocol-13
    (`LiftWHIR + LogUp-GKR`) over `GoldilocksExtension4` with SHA-512. -/
theorem liftWhirGkrPbs_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (liftWhirGkrPbsTotalRbrError goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 liftWhirGkrPbs_total_rbr_129 hQ

lemma liftWhirGkrPbsTotalRbrError_nonneg :
    0 ≤ liftWhirGkrPbsTotalRbrError goldExt4Size := by
  have hfold : ∀ (l : List ℕ) (acc : ℚ) (step : ℚ → ℕ → ℚ),
      0 ≤ acc → (∀ a i, 0 ≤ a → 0 ≤ step a i) → 0 ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc step hacc _; simpa using hacc
    | cons x xs ih =>
      intro acc step hacc hstep
      exact ih (step acc x) step (hstep acc x hacc) hstep
  have honem : ∀ b, 0 ≤ oneMinusDeltaUpper b := by
    intro b
    unfold oneMinusDeltaUpper
    split_ifs <;> positivity
  have htr : ∀ s q w f, 0 ≤ totalRbrError errJohnson s q w f := by
    intro s q w f
    unfold totalRbrError
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · unfold epsBatch; positivity
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold epsFoldBlock errJohnson
      exact add_nonneg ha (by positivity)
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold epsOod epsShift epsQuery
      exact add_nonneg (add_nonneg ha (by positivity))
        (add_nonneg (pow_nonneg (honem _) _) (by positivity))
    · unfold epsQuery
      exact pow_nonneg (honem _) _
  have hlift : ∀ s r q w f, 0 ≤ totalLiftWhirRbrError s r q w f := by
    intro s r q w f
    unfold totalLiftWhirRbrError epsLiftRowFold epsLiftDeep errJohnson
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
      (htr s q w f)
  unfold liftWhirGkrPbsTotalRbrError pbsAlgebraicPiopError epsLogUpGkrBatched epsLogUpGkrSingle
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (by positivity) (by positivity)) (by positivity)) (hlift _ _ _ _ _)) (hlift _ _ _ _ _))
    (totalMultiRootRbrError_nonneg _ _ _ _ _)) (totalMultiRootRbrError_nonneg _ _ _ _ _)

noncomputable section

/-- Direct `MeasureTheory` / `InputIndexedOracle.law` 128-bit SHA-512 ROM security theorem
    for Protocol-13 (`LiftWHIR + LogUp-GKR` over `GoldilocksExtension4`). -/
theorem liftWhirGkrPbs_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (forged collisionEvent : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ collisionEvent ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hcoll : (coins.prod law) collisionEvent ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal))
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((liftWhirGkrPbsTotalRbrError goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ liftWhirGkrPbsTotalRbrError_nonneg
    forged collisionEvent rbrFlipEvent hcover hcoll hflip).trans
    (ofReal_rat_le_of_le (liftWhirGkrPbs_end_to_end_work_128 hQ))

/-- Concrete ROM machine 128-bit security theorem for Protocol-13 (`LiftWHIR + LogUp-GKR`,
    `GoldilocksExtension4`, SHA-512) with the collision event discharged directly from
    `InputIndexedOracle.law` via `tape_sha512_collision_bound`. -/
theorem liftWhirGkr_machine_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((liftWhirGkrPbsTotalRbrError goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  liftWhirGkrPbs_rom_128 coins hQ forged (TapeSha512Collision inputs) rbrFlipEvent
    hcover (tape_sha512_collision_bound coins inputs hcoll_meas) hflip

end

/-! ### 4. Multi-Root Batched LiftWHIR (`R <= 34`, `544` rows) & Batched NTT Soundness -/

/-- Multi-root batched LiftWHIR soundness for Role 0 across up to `R = 34` committed tables
    (`34 * 16 = 544` interleaved base-field rows folded into one shared inner WHIR chain with
    a single fresh post-commitment DEEP OOD point and deduplicated Merkle multiproofs):
    covers batched NTT (`34` roots), Hadamard (`33` roots), decomposition linear (`18` roots),
    and LogUp-GKR lookup (`17` roots). -/
theorem goldRole0_lift_multiroot_rbr_132 :
    totalLiftWhirRbrError goldRole0LiftSchedule 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalLiftWhirRbrError, epsLiftRowFold, epsLiftDeep, totalRbrError,
    goldRole0LiftSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Multi-root batched LiftWHIR soundness for Role 1 across up to `R = 34` committed tables
    (`544` interleaved rows). -/
theorem goldRole1_lift_multiroot_rbr_132 :
    totalLiftWhirRbrError goldRole1LiftSchedule 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [totalLiftWhirRbrError, epsLiftRowFold, epsLiftDeep, totalRbrError,
    goldRole1LiftSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    epsBatch, epsFoldBlock, epsOod, epsShift, epsQuery, errJohnson, johnsonListSize,
    oneMinusDeltaUpper, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Schwartz-Zippel soundness error for sharing `width` independent random row-folding points
    across `numPairs` `(coefficient, evaluation)` NTT pairs after all `2 * numPairs` roots are
    bound in the transcript: `numPairs * (rowVars / |F|)^width`. -/
def epsBatchedNtt (numPairs rowVars width baseFieldSize : ℕ) : ℚ :=
  ((numPairs * rowVars ^ width : ℕ) : ℚ) / ((baseFieldSize ^ width : ℕ) : ℚ)

theorem batchedNtt_17_goldilocks_le :
    epsBatchedNtt 17 11 4 goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ) := by
  unfold epsBatchedNtt goldilocksPrime
  norm_num

/-- Total end-to-end Protocol-13 RBR soundness error with Multi-Root Batched LiftWHIR
    (`R <= 34`, `544` rows), shared-point Batched NTT (`17` pairs), and batched LogUp-GKR
    (main `n = 21` and key-switch `n = 13`). -/
def liftWhirGkrBatchedPbsTotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 4 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    totalLiftWhirRbrError goldRole0LiftSchedule 544 16 4 fieldSize +
    totalLiftWhirRbrError goldRole1LiftSchedule 544 16 4 fieldSize +
    totalMultiRootRbrError errJohnson goldRole2FastBlowup4Schedule 64 16 4 fieldSize +
    totalMultiRootRbrError errJohnson goldRole3FastBlowup4Schedule 64 16 4 fieldSize

theorem liftWhirGkrBatchedPbs_total_rbr_129 :
    liftWhirGkrBatchedPbsTotalRbrError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold liftWhirGkrBatchedPbsTotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have hntt := batchedNtt_17_goldilocks_le
  have hgkr1 := logUpGkr_main_ext4_le
  have hgkr2 := logUpGkr_ks_ext4_le
  have h0 := goldRole0_lift_multiroot_rbr_132
  have h1 := goldRole1_lift_multiroot_rbr_132
  have h2 := goldRole2_fast_blowup4_multiroot_ext4_rbr_132
  have h3 := goldRole3_fast_blowup4_multiroot_ext4_rbr_132
  have hsum :
      (5 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) +
        (3 : ℚ) * ((1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

/-- End-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for Multi-Root Batched
    LiftWHIR + LogUp-GKR Protocol-13 over `GoldilocksExtension4` with SHA-512. -/
theorem liftWhirGkrBatchedPbs_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (liftWhirGkrBatchedPbsTotalRbrError goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 liftWhirGkrBatchedPbs_total_rbr_129 hQ

lemma liftWhirGkrBatchedPbsTotalRbrError_nonneg :
    0 ≤ liftWhirGkrBatchedPbsTotalRbrError goldExt4Size := by
  have hfold : ∀ (l : List ℕ) (acc : ℚ) (step : ℚ → ℕ → ℚ),
      0 ≤ acc → (∀ a i, 0 ≤ a → 0 ≤ step a i) → 0 ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc step hacc _; simpa using hacc
    | cons x xs ih =>
      intro acc step hacc hstep
      exact ih (step acc x) step (hstep acc x hacc) hstep
  have honem : ∀ b, 0 ≤ oneMinusDeltaUpper b := by
    intro b
    unfold oneMinusDeltaUpper
    split_ifs <;> positivity
  have htr : ∀ s q w f, 0 ≤ totalRbrError errJohnson s q w f := by
    intro s q w f
    unfold totalRbrError
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · unfold epsBatch; positivity
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold epsFoldBlock errJohnson
      exact add_nonneg ha (by positivity)
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold epsOod epsShift epsQuery
      exact add_nonneg (add_nonneg ha (by positivity))
        (add_nonneg (pow_nonneg (honem _) _) (by positivity))
    · unfold epsQuery
      exact pow_nonneg (honem _) _
  have hlift : ∀ s r q w f, 0 ≤ totalLiftWhirRbrError s r q w f := by
    intro s r q w f
    unfold totalLiftWhirRbrError epsLiftRowFold epsLiftDeep errJohnson
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
      (htr s q w f)
  unfold liftWhirGkrBatchedPbsTotalRbrError pbsAlgebraicPiopError epsBatchedNtt
    epsLogUpGkrBatched epsLogUpGkrSingle
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (by positivity) (by positivity)) (by positivity)) (by positivity))
    (hlift _ _ _ _ _)) (hlift _ _ _ _ _))
    (totalMultiRootRbrError_nonneg _ _ _ _ _)) (totalMultiRootRbrError_nonneg _ _ _ _ _)

noncomputable section

/-- Direct `MeasureTheory` / `InputIndexedOracle.law` 128-bit SHA-512 ROM security theorem
    for Multi-Root Batched LiftWHIR + LogUp-GKR Protocol-13 over `GoldilocksExtension4`. -/
theorem liftWhirGkrBatchedPbs_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (forged collisionEvent : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ collisionEvent ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hcoll : (coins.prod law) collisionEvent ≤ ((Q : ENNReal) ^ 2) / ((2 ^ 512 : ℕ) : ENNReal))
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((liftWhirGkrBatchedPbsTotalRbrError goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ liftWhirGkrBatchedPbsTotalRbrError_nonneg
    forged collisionEvent rbrFlipEvent hcover hcoll hflip).trans
    (ofReal_rat_le_of_le (liftWhirGkrBatchedPbs_end_to_end_work_128 hQ))

/-- Concrete ROM machine 128-bit security theorem for Multi-Root Batched LiftWHIR + LogUp-GKR
    Protocol-13 (`GoldilocksExtension4`, SHA-512) with collisions discharged directly from
    `InputIndexedOracle.law` via `tape_sha512_collision_bound`. -/
theorem liftWhirGkrBatched_machine_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((liftWhirGkrBatchedPbsTotalRbrError goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  liftWhirGkrBatchedPbs_rom_128 coins hQ forged (TapeSha512Collision inputs) rbrFlipEvent
    hcover (tape_sha512_collision_bound coins inputs hcoll_meas) hflip

end

end FormalProof4FHE.HasteBoots.LiftWhirAndGkr
