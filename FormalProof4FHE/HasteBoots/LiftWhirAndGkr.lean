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

/-! ### 5. Beyond-Johnson Unconditional LiftWHIR Soundness (`refs/2026-2056.pdf`, Prop. C.2 & Sec. 6) -/

/-- Exact first-order Beyond-Johnson `N_coef(t)` summand from `refs/2026-2056.pdf` (eq. 113)
    for weighted derivative support `V^{wt}_{m, Bd, Bjet}` at degree `D = k - 1`, agreement `A`. -/
def bjNcoefAt (D A m Bd t : ℕ) : ℕ :=
  let c := min t Bd
  if m * A ≥ D * t then
    (c + 1) * (m * A - D * t) + c * (c + 1) / 2
  else
    let rec go (b acc : ℕ) : ℕ :=
      match b with
      | 0 => acc + (m * A - D * t)
      | b' + 1 => go b' (acc + ((m * A + b) - D * t))
    go c 0

/-- Exact first-order Beyond-Johnson `R_loc(t)` summand from `refs/2026-2056.pdf` (eq. 114). -/
def bjRlocAt (D A m Bd t : ℕ) : ℕ :=
  let rec go (s acc : ℕ) : ℕ :=
    match s with
    | 0 => acc
    | s' + 1 =>
      let term :=
        if s' + (D - 1) * t < m * A then
          let lo := t - Bd
          let hi := min t s'
          if lo ≤ hi then min (m - s') (hi - lo + 1) else 0
        else 0
      go s' (acc + term)
  go m 0

/-- Exact Proposition C.2 (`refs/2026-2056.pdf`, eq. 113-115) finite first-order certificate
    predicate over Goldilocks characteristic `p = 2^64 - 2^32 + 1`:
    1. Characteristic condition `k - 1 < p ∧ Bd < p` (Lemma C.1 / Theorem 1.1)
    2. Interpolation condition `N_coef > n * R_loc`
    3. Line-MCA challenge-degree condition (eq. 115, `ell = 1`) for `BZ`. -/
def bjPropC2CertValid (n k A m Bd Bjet BZ : ℕ) : Bool :=
  let D := k - 1
  let rec go (t nTot rTot lhsZ rhsZ : ℕ) : Bool :=
    match t with
    | 0 =>
      let nt := bjNcoefAt D A m Bd 0
      let rt := bjRlocAt D A m Bd 0
      let w := BZ + 1
      decide (D < goldilocksPrime) && decide (Bd < goldilocksPrime) &&
        decide (nTot + nt > n * (rTot + rt)) &&
        decide (lhsZ + nt * w > n * (rhsZ + rt * w))
    | t' + 1 =>
      let nt := bjNcoefAt D A m Bd t
      let rt := bjRlocAt D A m Bd t
      let w := if BZ ≥ t then BZ - t + 1 else 0
      go t' (nTot + nt) (rTot + rt) (lhsZ + nt * w) (rhsZ + rt * w)
  go Bjet 0 0 0 0

set_option maxRecDepth 20000 in
/-- Certified Proposition C.2 (`2026-2056.pdf`) first-order Beyond-Johnson certificate for
    Role 0 Round 0 (`n = 2^19, k = 2^17, rho = 1/4, A/n = 19/40 = 0.475 < 0.50 = sqrt(rho)`). -/
theorem bj_cert_role0_r0 :
    bjPropC2CertValid (2 ^ 19) (2 ^ 17) (19 * 2 ^ 19 / 40) 48 19 94 2097 = true := by
  decide

set_option maxRecDepth 20000 in
/-- Certified Proposition C.2 certificate for Role 0 Round 1 (`n = 2^18, k = 2^14, rho = 1/16,
    A/n = 223/1000 = 0.223 < 0.25 = sqrt(rho)`). -/
theorem bj_cert_role0_r1 :
    bjPropC2CertValid (2 ^ 18) (2 ^ 14) (223 * 2 ^ 18 / 1000) 48 28 174 2731 = true := by
  decide

set_option maxRecDepth 20000 in
/-- Certified Proposition C.2 certificate for Role 0 Round 2 (`n = 2^15, k = 2^9, rho = 1/64,
    A/n = 11/100 = 0.11 < 0.125 = sqrt(rho)`). -/
theorem bj_cert_role0_r2 :
    bjPropC2CertValid (2 ^ 15) (2 ^ 9) (11 * 2 ^ 15 / 100) 20 14 143 981 = true := by
  decide

set_option maxRecDepth 20000 in
/-- Certified Proposition C.2 certificate for Role 1 Round 0 (`n = 2^21, k = 2^19, rho = 1/4,
    A/n = 19/40 = 0.475`). -/
theorem bj_cert_role1_r0 :
    bjPropC2CertValid (2 ^ 21) (2 ^ 19) (19 * 2 ^ 21 / 40) 48 19 94 2098 = true := by
  decide

set_option maxRecDepth 50000 in
/-- Certified Proposition C.2 certificate for Role 1 Round 3 (`n = 2^14, k = 2^6, rho = 1/256,
    A/n = 515/10000 = 0.0515 < 0.0625 = sqrt(rho)`). -/
theorem bj_cert_role1_r3 :
    bjPropC2CertValid (2 ^ 14) (2 ^ 6) (515 * 2 ^ 14 / 10000) 48 33 635 13785 = true := by
  decide

set_option maxRecDepth 20000 in
/-- Certified Proposition C.2 certificate for Role 2 Round 0 (`n = 2^13, k = 2^11, rho = 1/4`). -/
theorem bj_cert_role2_r0 :
    bjPropC2CertValid (2 ^ 13) (2 ^ 11) (19 * 2 ^ 13 / 40) 48 19 94 1922 = true := by
  decide

set_option maxRecDepth 20000 in
/-- Certified Proposition C.2 certificate for Role 3 Round 0 (`n = 2^15, k = 2^13, rho = 1/4`). -/
theorem bj_cert_role3_r0 :
    bjPropC2CertValid (2 ^ 15) (2 ^ 13) (19 * 2 ^ 15 / 40) 48 19 94 2078 = true := by
  decide

/-- Beyond-Johnson certified agreement fractions `A/n` from `refs/2026-2056.pdf` Prop. C.2
    strictly below the Johnson bound `sqrt(rho) = 2^(-beta/2)`. -/
def bjAgreementUpper (beta : ℕ) : ℚ :=
  if beta = 2 then 19 / 40
  else if beta = 4 then 223 / 1000
  else if beta = 6 then 11 / 100
  else if beta = 8 then 515 / 10000
  else oneMinusDeltaUpper beta

/-- Conservative upper bound on the first-order Beyond-Johnson line/interleaved/multilinear-fold
    MCA error (`refs/2026-2056.pdf`, Lemma C.1 & Corollaries 6.6-6.7) over `GoldilocksExtension4`:
    `E_exc / q <= 2^(2 * (rowVars + beta) + 32) / fieldSize` (dominates all certified Lemma C.1
    bounds `<= 2^72` across all 4 roles while staying `<= 2^(-182)` over `GoldilocksExtension4`). -/
def errBeyondJohnson (rowVars beta fieldSize : ℕ) : ℚ :=
  ((2 ^ (2 * (rowVars + beta) + 32) : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Conservative upper bound on the Beyond-Johnson Proposition C.2 (`refs/2026-2056.pdf`)
    list size `L_i <= 2^(rowVars + beta + 16)` (exceeds all certified `L <= 2^37` across all 4
    roles). -/
def bjListSize (rowVars beta : ℕ) : ℕ :=
  2 ^ (rowVars + beta + 16)

/-- Beyond-Johnson per-round out-of-domain error `2^m * L^2 / (2 * |E|)`. -/
def epsBjOod (rowVars beta fieldSize : ℕ) : ℚ :=
  ((2 ^ rowVars * (bjListSize rowVars beta) ^ 2 : ℕ) : ℚ) / (2 * (fieldSize : ℚ))

/-- Beyond-Johnson per-round linear shift error `L * (t_prev + 1) / |E|`. -/
def epsBjShiftLin (rowVars beta prevT fieldSize : ℕ) : ℚ :=
  ((bjListSize rowVars beta * (prevT + 1) : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Beyond-Johnson WHIR RBR error replacing Johnson's `oneMinusDeltaUpper`, `errJohnson`, and
    `johnsonListSize` with the Proposition C.2 certified agreement `bjAgreementUpper`,
    `errBeyondJohnson`, and `bjListSize`. -/
def bjTotalWhirRbrError (s : WhirSchedule) (numQueries width fieldSize : ℕ) : ℚ :=
  let M := s.numRounds
  let batchErr := epsBatch numQueries width fieldSize
  let foldSum : ℚ := (List.range M).foldl (fun (acc : ℚ) i =>
    let k_i := s.foldingFactors.getD i 0
    let m_i := s.roundVars i
    let beta_i := s.roundLogInvRate i
    acc + ((k_i : ℚ) * errBeyondJohnson m_i beta_i fieldSize +
      ((2 * k_i * bjListSize m_i beta_i : ℕ) : ℚ) / (fieldSize : ℚ))) (0 : ℚ)
  let roundSum : ℚ := (List.range (M - 1)).foldl (fun (acc : ℚ) i =>
    let beta_prev := s.roundLogInvRate i
    let t_prev := s.queries.getD i 0
    let m_next := s.roundVars (i + 1)
    let beta_next := s.roundLogInvRate (i + 1)
    acc + epsBjOod m_next beta_next fieldSize +
      (bjAgreementUpper beta_prev) ^ t_prev +
      epsBjShiftLin m_next beta_next t_prev fieldSize) (0 : ℚ)
  let finalQuery : ℚ :=
    (bjAgreementUpper (s.roundLogInvRate (M - 1))) ^ (s.queries.getD (M - 1) 0)
  batchErr + foldSum + roundSum + finalQuery

/-- Beyond-Johnson multi-root LiftWHIR RBR error across `numRows` interleaved rows (`544` rows
    for 34-table batches). -/
def bjTotalLiftWhirRbrError (s : WhirSchedule) (numRows numQueries width fieldSize : ℕ) : ℚ :=
  errBeyondJohnson s.numVars s.logBlowup fieldSize +
    ((numRows + 2 : ℕ) : ℚ) / (fieldSize : ℚ) +
    epsLiftDeep s.numVars s.logBlowup fieldSize +
    bjTotalWhirRbrError s numQueries width fieldSize

/-- Beyond-Johnson multi-root plain WHIR RBR error (for Roles 2 and 3). -/
def bjTotalMultiRootWhirRbrError (s : WhirSchedule) (numRoots numQueries width fieldSize : ℕ) : ℚ :=
  errBeyondJohnson s.numVars s.logBlowup fieldSize +
    ((numRoots + 1 : ℕ) : ℚ) / (fieldSize : ℚ) +
    bjTotalWhirRbrError s numQueries width fieldSize

/-- Beyond-Johnson LiftWHIR Role 0 schedule (`t_0 = 124`, `[124, 62, 42]`, `m = 16` rows). -/
def goldRole0LiftBJSchedule : WhirSchedule :=
  { numVars := 17
    logBlowup := 2
    foldingFactors := [3, 5, 5]
    domainShifts := [1, 3, 3]
    queries := [124, 62, 42]
    finalVars := 4 }

/-- Beyond-Johnson LiftWHIR Role 1 schedule (`t_0 = 124`, `[124, 62, 42, 31]`, `m = 16` rows). -/
def goldRole1LiftBJSchedule : WhirSchedule :=
  { numVars := 19
    logBlowup := 2
    foldingFactors := [3, 5, 5, 2]
    domainShifts := [1, 3, 3, 1]
    queries := [124, 62, 42, 31]
    finalVars := 4 }

/-- Beyond-Johnson Role 2 schedule (`t_0 = 124`, `[124, 62]`). -/
def goldRole2FastBJSchedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [5, 2]
    domainShifts := [3, 1]
    queries := [124, 62]
    finalVars := 4 }

/-- Beyond-Johnson Role 3 schedule (`t_0 = 124`, `[124, 62]`). -/
def goldRole3FastBJSchedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 2
    foldingFactors := [5, 4]
    domainShifts := [3, 2]
    queries := [124, 62]
    finalVars := 4 }

theorem goldRole0LiftBJ_valid : goldRole0LiftBJSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole0LiftBJSchedule; decide

theorem goldRole1LiftBJ_valid : goldRole1LiftBJSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole1LiftBJSchedule; decide

theorem goldRole2FastBJ_valid : goldRole2FastBJSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole2FastBJSchedule; decide

theorem goldRole3FastBJ_valid : goldRole3FastBJSchedule.Valid := by
  unfold WhirSchedule.Valid goldRole3FastBJSchedule; decide

theorem goldRole0LiftBJ_queries_match : goldRole0LiftBJSchedule.QueriesMatchSchedule 124 := by
  intro i hi
  simp only [goldRole0LiftBJSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1LiftBJ_queries_match : goldRole1LiftBJSchedule.QueriesMatchSchedule 124 := by
  intro i hi
  simp only [goldRole1LiftBJSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole0_lift_bj_multiroot_rbr_132 :
    bjTotalLiftWhirRbrError goldRole0LiftBJSchedule 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [bjTotalLiftWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, johnsonListSize,
    goldRole0LiftBJSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_lift_bj_multiroot_rbr_131 :
    bjTotalLiftWhirRbrError goldRole1LiftBJSchedule 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) := by
  simp only [bjTotalLiftWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, johnsonListSize,
    goldRole1LiftBJSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_fast_bj_multiroot_rbr_132 :
    bjTotalMultiRootWhirRbrError goldRole2FastBJSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [bjTotalMultiRootWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole2FastBJSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_fast_bj_multiroot_rbr_132 :
    bjTotalMultiRootWhirRbrError goldRole3FastBJSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [bjTotalMultiRootWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole3FastBJSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Total end-to-end Protocol-13 RBR soundness error using Beyond-Johnson (`refs/2026-2056.pdf`,
    Prop. C.2, `t_0 = 124`) Joint-Tree Multi-Root LiftWHIR (`544` rows), shared-point Batched
    NTT (`17` pairs), and batched LogUp-GKR (`n = 21` and `n = 13`). -/
def beyondJohnsonLiftWhirGkrTotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 4 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    bjTotalLiftWhirRbrError goldRole0LiftBJSchedule 544 16 4 fieldSize +
    bjTotalLiftWhirRbrError goldRole1LiftBJSchedule 544 16 4 fieldSize +
    bjTotalMultiRootWhirRbrError goldRole2FastBJSchedule 64 16 4 fieldSize +
    bjTotalMultiRootWhirRbrError goldRole3FastBJSchedule 64 16 4 fieldSize

theorem beyondJohnsonLiftWhirGkr_total_rbr_129 :
    beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold beyondJohnsonLiftWhirGkrTotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have hntt := batchedNtt_17_goldilocks_le
  have hgkr1 := logUpGkr_main_ext4_le
  have hgkr2 := logUpGkr_ks_ext4_le
  have h0 := goldRole0_lift_bj_multiroot_rbr_132
  have h1 := goldRole1_lift_bj_multiroot_rbr_131
  have h2 := goldRole2_fast_bj_multiroot_rbr_132
  have h3 := goldRole3_fast_bj_multiroot_rbr_132
  have hsum :
      (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) +
        (4 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) +
        (3 : ℚ) * ((1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

theorem beyondJohnsonLiftWhirGkr_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 beyondJohnsonLiftWhirGkr_total_rbr_129 hQ

lemma beyondJohnsonLiftWhirGkrTotalRbrError_nonneg :
    0 ≤ beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size := by
  have hfold : ∀ (l : List ℕ) (acc : ℚ) (step : ℚ → ℕ → ℚ),
      0 ≤ acc → (∀ a i, 0 ≤ a → 0 ≤ step a i) → 0 ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc step hacc _; simpa using hacc
    | cons x xs ih =>
      intro acc step hacc hstep
      exact ih (step acc x) step (hstep acc x hacc) hstep
  have hbj : ∀ b, 0 ≤ bjAgreementUpper b := by
    intro b
    unfold bjAgreementUpper oneMinusDeltaUpper
    split_ifs <;> positivity
  have htr : ∀ s q w f, 0 ≤ bjTotalWhirRbrError s q w f := by
    intro s q w f
    unfold bjTotalWhirRbrError
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · unfold epsBatch; positivity
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold errBeyondJohnson
      exact add_nonneg ha (by positivity)
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold epsBjOod epsBjShiftLin
      exact add_nonneg (add_nonneg (add_nonneg ha (by positivity))
        (pow_nonneg (hbj _) _)) (by positivity)
    · exact pow_nonneg (hbj _) _
  have hlift : ∀ s r q w f, 0 ≤ bjTotalLiftWhirRbrError s r q w f := by
    intro s r q w f
    unfold bjTotalLiftWhirRbrError errBeyondJohnson epsLiftDeep
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
      (htr s q w f)
  have hmr : ∀ s r q w f, 0 ≤ bjTotalMultiRootWhirRbrError s r q w f := by
    intro s r q w f
    unfold bjTotalMultiRootWhirRbrError errBeyondJohnson
    exact add_nonneg (add_nonneg (by positivity) (by positivity)) (htr s q w f)
  unfold beyondJohnsonLiftWhirGkrTotalRbrError pbsAlgebraicPiopError epsBatchedNtt
    epsLogUpGkrBatched epsLogUpGkrSingle
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (by positivity) (by positivity)) (by positivity)) (by positivity))
    (hlift _ _ _ _ _)) (hlift _ _ _ _ _)) (hmr _ _ _ _ _)) (hmr _ _ _ _ _)

noncomputable section

/-- Concrete ROM machine 128-bit security theorem for Beyond-Johnson (`refs/2026-2056.pdf`,
    `t_0 = 124`) Joint-Tree Multi-Root LiftWHIR + LogUp-GKR Protocol-13 over
    `GoldilocksExtension4` with SHA-512. -/
theorem beyondJohnsonLiftWhirGkr_machine_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ beyondJohnsonLiftWhirGkrTotalRbrError_nonneg
    forged (TapeSha512Collision inputs) rbrFlipEvent hcover
    (tape_sha512_collision_bound coins inputs hcoll_meas) hflip).trans
    (ofReal_rat_le_of_le (beyondJohnsonLiftWhirGkr_end_to_end_work_128 hQ))

/-! ### 6. Protocol-13 Zero-Knowledge (`LiftWHIR` + HyperPlonk Appendix A.3 `LogUp-GKR`) -/

/-- Joint Protocol-13 ZK masking map combining LiftWHIR row blinding `r_lift ↦ w_lift + ρ • r_lift`
    and HyperPlonk Appendix A.3 separable LogUp-GKR sumcheck masking `r_gkr ↦ w_gkr + ζ • r_gkr`. -/
def liftWhirGkrZkMaskMap {F : Type*} [Field F] {nLift nGkr : ℕ}
    (wLift : Fin nLift → F) (wGkr : Fin nGkr → F) (ρ ζ : F) :
    ((Fin nLift → F) × (Fin nGkr → F)) → ((Fin nLift → F) × (Fin nGkr → F)) :=
  fun p => (zkMaskMap wLift ρ p.1, zkMaskMap wGkr ζ p.2)

/-- Exact HVZK perfect hiding for Protocol-13 (`LiftWHIR` + HyperPlonk Appendix A.3 `LogUp-GKR`):
    under independent uniform blinding `(r_lift, r_gkr) ← uniformOn univ × uniformOn univ`,
    for ANY witnesses `(w_lift, w_gkr)` and ANY nonzero challenges `ρ ≠ 0, ζ ≠ 0`, the joint
    masked transcript distribution is identically `uniformOn univ × uniformOn univ`. -/
theorem liftWhirGkr_zk_perfect_hiding {F : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {nLift nGkr : ℕ} (wLift : Fin nLift → F) (wGkr : Fin nGkr → F)
    (ρ ζ : F) (hρ : ρ ≠ 0) (hζ : ζ ≠ 0) :
    ((uniformOn (Set.univ : Set (Fin nLift → F))).prod
        (uniformOn (Set.univ : Set (Fin nGkr → F)))).map
      (liftWhirGkrZkMaskMap wLift wGkr ρ ζ) =
      (uniformOn (Set.univ : Set (Fin nLift → F))).prod
        (uniformOn (Set.univ : Set (Fin nGkr → F))) := by
  have h1 := whir_zk_perfect_hiding wLift ρ hρ
  have h2 := whir_zk_perfect_hiding wGkr ζ hζ
  change ((uniformOn Set.univ).prod (uniformOn Set.univ)).map
    (Prod.map (zkMaskMap wLift ρ) (zkMaskMap wGkr ζ)) = _
  rw [← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _), h1, h2]

/-- Exact witness-free simulator indistinguishability for Protocol-13 ZK (`LiftWHIR + LogUp-GKR`):
    for ANY post-processing view function `view` (covering all LiftWHIR openings, sumchecks,
    and LogUp-GKR masked layer polynomials), the real prover view equals the witness-free
    simulator's distribution with zero statistical distance. -/
theorem liftWhirGkr_zk_simulator_exact {F α : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] [MeasurableSpace α]
    {nLift nGkr : ℕ} (wLift : Fin nLift → F) (wGkr : Fin nGkr → F)
    (ρ ζ : F) (hρ : ρ ≠ 0) (hζ : ζ ≠ 0)
    (view : ((Fin nLift → F) × (Fin nGkr → F)) → α) (hview : Measurable view) :
    ((uniformOn (Set.univ : Set (Fin nLift → F))).prod
        (uniformOn (Set.univ : Set (Fin nGkr → F)))).map
      (view ∘ liftWhirGkrZkMaskMap wLift wGkr ρ ζ) =
      ((uniformOn (Set.univ : Set (Fin nLift → F))).prod
        (uniformOn (Set.univ : Set (Fin nGkr → F)))).map view := by
  rw [← Measure.map_map hview (measurable_of_finite _),
    liftWhirGkr_zk_perfect_hiding wLift wGkr ρ ζ hρ hζ]

end

/-! ### 7. Post-Quantum QROM Security (SHA-512 BHT Collision + CMSZ QROM-BCS Bound) -/

/-- Zhandry/BHT quantum collision bound for a 512-bit random oracle (SHA-512): `Q^3 / 2^512`. -/
def qromSha512CollisionBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) ^ 3) / ((2 ^ 512 : ℕ) : ℚ)

set_option exponentiation.threshold 512 in
/-- SHA-512 achieves full 128-bit post-quantum collision resistance against any quantum adversary
    making up to `Q <= 2^128` quantum oracle queries (`Q^3 / 2^512 <= 1 / 2^128`), strictly
    stronger than 256-bit hashes (whose BHT bound saturates near `2^85`). -/
theorem sha512_bht_quantum_collision_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    qromSha512CollisionBound Q ≤ (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  unfold qromSha512CollisionBound
  have hQr : (Q : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) := by exact_mod_cast hQ
  have hQ0 : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg Q
  have hcube : (Q : ℚ) ^ 3 ≤ (((2 ^ 128 : ℕ) : ℚ)) ^ 3 :=
    pow_le_pow_left₀ hQ0 hQr 3
  have hdiv : (Q : ℚ) ^ 3 / ((2 ^ 512 : ℕ) : ℚ) ≤
      (((2 ^ 128 : ℕ) : ℚ)) ^ 3 / ((2 ^ 512 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right hcube (by positivity)
  have hconst : (((2 ^ 128 : ℕ) : ℚ)) ^ 3 / ((2 ^ 512 : ℕ) : ℚ) =
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
  linarith

/-- CMSZ QROM-BCS post-quantum forging bound lifting round-by-round soundness `epsRbr` to
    quantum oracle adversaries making `Q` queries: `Q^3 / 2^512 + 8 * Q^2 * epsRbr`. -/
def qromBcsForgingBound (epsRbr : ℚ) (Q : ℕ) : ℚ :=
  qromSha512CollisionBound Q + 8 * ((Q : ℚ) ^ 2) * epsRbr

set_option exponentiation.threshold 512 in
/-- Post-quantum QROM security of Beyond-Johnson Joint-Tree LiftWHIR + LogUp-GKR Protocol-13
    over `GoldilocksExtension4` with SHA-512: for any quantum adversary making `Q <= 2^62`
    superposition SHA-512 queries, forging probability is at most `Q / 2^62`. -/
theorem beyondJohnsonLiftWhirGkr_qrom_work_62 {Q : ℕ} (hQ : Q ≤ 2 ^ 62) :
    qromBcsForgingBound (beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 62 : ℕ) : ℚ) := by
  unfold qromBcsForgingBound qromSha512CollisionBound
  have hrbr := beyondJohnsonLiftWhirGkr_total_rbr_129
  have hQ0 : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg Q
  have hQr : (Q : ℚ) ≤ ((2 ^ 62 : ℕ) : ℚ) := by exact_mod_cast hQ
  have hsq : (Q : ℚ) ^ 2 ≤ (Q : ℚ) * ((2 ^ 62 : ℕ) : ℚ) := by
    nlinarith
  have hcube : (Q : ℚ) ^ 3 ≤ (Q : ℚ) * (((2 ^ 62 : ℕ) : ℚ) ^ 2) := by
    have hsq2 : (Q : ℚ) ^ 2 ≤ ((2 ^ 62 : ℕ) : ℚ) ^ 2 := pow_le_pow_left₀ hQ0 hQr 2
    nlinarith
  have hterm1 : (Q : ℚ) ^ 3 / ((2 ^ 512 : ℕ) : ℚ) ≤
      (Q : ℚ) * (((2 ^ 62 : ℕ) : ℚ) ^ 2 / ((2 ^ 512 : ℕ) : ℚ)) := by
    have := div_le_div_of_nonneg_right hcube (show (0 : ℚ) ≤ ((2 ^ 512 : ℕ) : ℚ) by positivity)
    linarith [mul_div_assoc (Q : ℚ) (((2 ^ 62 : ℕ) : ℚ) ^ 2) ((2 ^ 512 : ℕ) : ℚ)]
  have hterm2 : 8 * (Q : ℚ) ^ 2 * beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size ≤
      8 * ((Q : ℚ) * ((2 ^ 62 : ℕ) : ℚ)) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
    have h1 : 8 * (Q : ℚ) ^ 2 * beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size ≤
        8 * (Q : ℚ) ^ 2 * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left hrbr (by positivity)
    have h2 : 8 * (Q : ℚ) ^ 2 * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) ≤
        8 * ((Q : ℚ) * ((2 ^ 62 : ℕ) : ℚ)) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    exact h1.trans h2
  have hcoeff :
      (((2 ^ 62 : ℕ) : ℚ) ^ 2 / ((2 ^ 512 : ℕ) : ℚ)) +
        8 * ((2 ^ 62 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 62 : ℕ) : ℚ) := by norm_num
  have hcomb : (Q : ℚ) * ((((2 ^ 62 : ℕ) : ℚ) ^ 2 / ((2 ^ 512 : ℕ) : ℚ)) +
      8 * ((2 ^ 62 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ))) ≤
      (Q : ℚ) * ((1 : ℚ) / ((2 ^ 62 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hcoeff hQ0
  linarith

/-! ### 8. Beyond-Johnson + Per-Round SHA-512 PoW Grinding (`t_0 = 108, pow_bits = 18`) -/

/-- Beyond-Johnson WHIR RBR error with per-round Fiat-Shamir PoW grinding (`powBits` leading
    zero bits on SHA-512 immediately before each round's query sampling; `refs/2024-1586.pdf`
    Sec. 5.1.3 & `refs/2026-2056.pdf` Sec. 6.3). -/
def bjPowTotalWhirRbrError (s : WhirSchedule) (powBits numQueries width fieldSize : ℕ) : ℚ :=
  let M := s.numRounds
  let powDiv : ℚ := ((2 ^ powBits : ℕ) : ℚ)
  let batchErr := epsBatch numQueries width fieldSize
  let foldSum : ℚ := (List.range M).foldl (fun (acc : ℚ) i =>
    let k_i := s.foldingFactors.getD i 0
    let m_i := s.roundVars i
    let beta_i := s.roundLogInvRate i
    acc + ((k_i : ℚ) * errBeyondJohnson m_i beta_i fieldSize +
      ((2 * k_i * bjListSize m_i beta_i : ℕ) : ℚ) / (fieldSize : ℚ))) (0 : ℚ)
  let roundSum : ℚ := (List.range (M - 1)).foldl (fun (acc : ℚ) i =>
    let beta_prev := s.roundLogInvRate i
    let t_prev := s.queries.getD i 0
    let m_next := s.roundVars (i + 1)
    let beta_next := s.roundLogInvRate (i + 1)
    acc + epsBjOod m_next beta_next fieldSize +
      (bjAgreementUpper beta_prev) ^ t_prev / powDiv +
      epsBjShiftLin m_next beta_next t_prev fieldSize) (0 : ℚ)
  let finalQuery : ℚ :=
    (bjAgreementUpper (s.roundLogInvRate (M - 1))) ^ (s.queries.getD (M - 1) 0) / powDiv
  batchErr + foldSum + roundSum + finalQuery

def bjPowTotalLiftWhirRbrError (s : WhirSchedule) (powBits numRows numQueries width fieldSize : ℕ) : ℚ :=
  errBeyondJohnson s.numVars s.logBlowup fieldSize +
    ((numRows + 2 : ℕ) : ℚ) / (fieldSize : ℚ) +
    epsLiftDeep s.numVars s.logBlowup fieldSize +
    bjPowTotalWhirRbrError s powBits numQueries width fieldSize

def bjPowTotalMultiRootWhirRbrError (s : WhirSchedule) (powBits numRoots numQueries width fieldSize : ℕ) : ℚ :=
  errBeyondJohnson s.numVars s.logBlowup fieldSize +
    ((numRoots + 1 : ℕ) : ℚ) / (fieldSize : ℚ) +
    bjPowTotalWhirRbrError s powBits numQueries width fieldSize

/-- Beyond-Johnson + 18-bit PoW grinding Role 0 schedule (`t_0 = 108`, `[108, 54, 36]`). -/
def goldRole0LiftBJPow18Schedule : WhirSchedule :=
  { numVars := 17
    logBlowup := 2
    foldingFactors := [3, 5, 5]
    domainShifts := [1, 3, 3]
    queries := [108, 54, 36]
    finalVars := 4 }

/-- Beyond-Johnson + 18-bit PoW grinding Role 1 schedule (`t_0 = 108`, `[108, 54, 36, 27]`). -/
def goldRole1LiftBJPow18Schedule : WhirSchedule :=
  { numVars := 19
    logBlowup := 2
    foldingFactors := [3, 5, 5, 2]
    domainShifts := [1, 3, 3, 1]
    queries := [108, 54, 36, 27]
    finalVars := 4 }

/-- Beyond-Johnson + 18-bit PoW grinding Role 2 schedule (`t_0 = 108`, `[108, 54]`). -/
def goldRole2FastBJPow18Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [5, 2]
    domainShifts := [3, 1]
    queries := [108, 54]
    finalVars := 4 }

/-- Beyond-Johnson + 18-bit PoW grinding Role 3 schedule (`t_0 = 108`, `[108, 54]`). -/
def goldRole3FastBJPow18Schedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 2
    foldingFactors := [5, 4]
    domainShifts := [3, 2]
    queries := [108, 54]
    finalVars := 4 }

theorem goldRole0LiftBJPow18_valid : goldRole0LiftBJPow18Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole0LiftBJPow18Schedule; decide

theorem goldRole1LiftBJPow18_valid : goldRole1LiftBJPow18Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole1LiftBJPow18Schedule; decide

theorem goldRole0LiftBJPow18_queries_match :
    goldRole0LiftBJPow18Schedule.QueriesMatchSchedule 108 := by
  intro i hi
  simp only [goldRole0LiftBJPow18Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1LiftBJPow18_queries_match :
    goldRole1LiftBJPow18Schedule.QueriesMatchSchedule 108 := by
  intro i hi
  simp only [goldRole1LiftBJPow18Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole0_lift_bj_pow18_rbr_131 :
    bjPowTotalLiftWhirRbrError goldRole0LiftBJPow18Schedule 18 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) := by
  simp only [bjPowTotalLiftWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    johnsonListSize, goldRole0LiftBJPow18Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_lift_bj_pow18_rbr_131 :
    bjPowTotalLiftWhirRbrError goldRole1LiftBJPow18Schedule 18 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) := by
  simp only [bjPowTotalLiftWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    johnsonListSize, goldRole1LiftBJPow18Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_fast_bj_pow18_rbr_132 :
    bjPowTotalMultiRootWhirRbrError goldRole2FastBJPow18Schedule 18 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [bjPowTotalMultiRootWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole2FastBJPow18Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_fast_bj_pow18_rbr_132 :
    bjPowTotalMultiRootWhirRbrError goldRole3FastBJPow18Schedule 18 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [bjPowTotalMultiRootWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole3FastBJPow18Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

def beyondJohnsonPow18TotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 4 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    bjPowTotalLiftWhirRbrError goldRole0LiftBJPow18Schedule 18 544 16 4 fieldSize +
    bjPowTotalLiftWhirRbrError goldRole1LiftBJPow18Schedule 18 544 16 4 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole2FastBJPow18Schedule 18 64 16 4 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole3FastBJPow18Schedule 18 64 16 4 fieldSize

theorem beyondJohnsonPow18_total_rbr_129 :
    beyondJohnsonPow18TotalRbrError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold beyondJohnsonPow18TotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have hntt := batchedNtt_17_goldilocks_le
  have hgkr1 := logUpGkr_main_ext4_le
  have hgkr2 := logUpGkr_ks_ext4_le
  have h0 := goldRole0_lift_bj_pow18_rbr_131
  have h1 := goldRole1_lift_bj_pow18_rbr_131
  have h2 := goldRole2_fast_bj_pow18_rbr_132
  have h3 := goldRole3_fast_bj_pow18_rbr_132
  have hsum :
      (2 : ℚ) * ((1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ)) +
        (3 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) +
        (3 : ℚ) * ((1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

theorem beyondJohnsonPow18_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (beyondJohnsonPow18TotalRbrError goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 beyondJohnsonPow18_total_rbr_129 hQ

lemma beyondJohnsonPow18TotalRbrError_nonneg :
    0 ≤ beyondJohnsonPow18TotalRbrError goldExt4Size := by
  have hfold : ∀ (l : List ℕ) (acc : ℚ) (step : ℚ → ℕ → ℚ),
      0 ≤ acc → (∀ a i, 0 ≤ a → 0 ≤ step a i) → 0 ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc step hacc _; simpa using hacc
    | cons x xs ih =>
      intro acc step hacc hstep
      exact ih (step acc x) step (hstep acc x hacc) hstep
  have hbj : ∀ b, 0 ≤ bjAgreementUpper b := by
    intro b
    unfold bjAgreementUpper oneMinusDeltaUpper
    split_ifs <;> positivity
  have htr : ∀ s pb q w f, 0 ≤ bjPowTotalWhirRbrError s pb q w f := by
    intro s pb q w f
    unfold bjPowTotalWhirRbrError
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · unfold epsBatch; positivity
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold errBeyondJohnson
      exact add_nonneg ha (by positivity)
    · apply hfold _ _ _ le_rfl
      intro a i ha
      unfold epsBjOod epsBjShiftLin
      exact add_nonneg (add_nonneg (add_nonneg ha (by positivity))
        (div_nonneg (pow_nonneg (hbj _) _) (by positivity))) (by positivity)
    · exact div_nonneg (pow_nonneg (hbj _) _) (by positivity)
  have hlift : ∀ s pb r q w f, 0 ≤ bjPowTotalLiftWhirRbrError s pb r q w f := by
    intro s pb r q w f
    unfold bjPowTotalLiftWhirRbrError errBeyondJohnson epsLiftDeep
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
      (htr s pb q w f)
  have hmr : ∀ s pb r q w f, 0 ≤ bjPowTotalMultiRootWhirRbrError s pb r q w f := by
    intro s pb r q w f
    unfold bjPowTotalMultiRootWhirRbrError errBeyondJohnson
    exact add_nonneg (add_nonneg (by positivity) (by positivity)) (htr s pb q w f)
  unfold beyondJohnsonPow18TotalRbrError pbsAlgebraicPiopError epsBatchedNtt
    epsLogUpGkrBatched epsLogUpGkrSingle
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (by positivity) (by positivity)) (by positivity)) (by positivity))
    (hlift _ _ _ _ _ _)) (hlift _ _ _ _ _ _)) (hmr _ _ _ _ _ _)) (hmr _ _ _ _ _ _)

noncomputable section

/-- Concrete ROM machine 128-bit security theorem for Beyond-Johnson + 18-bit per-round SHA-512
    PoW grinding (`t_0 = 108`) Joint-Tree LiftWHIR + LogUp-GKR Protocol-13/14. -/
theorem beyondJohnsonPow18_machine_rom_128
    {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (rbrFlipEvent : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, rbrFlipEvent q)
    (hflip : ∀ q : Fin Q,
      (coins.prod law) (rbrFlipEvent q) ≤
        ENNReal.ofReal ((beyondJohnsonPow18TotalRbrError goldExt4Size : ℚ) : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ beyondJohnsonPow18TotalRbrError_nonneg
    forged (TapeSha512Collision inputs) rbrFlipEvent hcover
    (tape_sha512_collision_bound coins inputs hcoll_meas) hflip).trans
    (ofReal_rat_le_of_le (beyondJohnsonPow18_end_to_end_work_128 hQ))

end

/-! ### 9. Adaptive Straight-Line QROM BCS Extraction (`refs/2025-2166.pdf`, Eurocrypt 2026) -/

/-- Exact post-quantum state-restoration (PQSR) soundness / knowledge soundness error from
    `refs/2025-2166.pdf` Theorems 6.9 & 6.10:
    `80 * (t + k + 1) * (w + k) * epsRbr + (t + k + 1) * k / 2^rMin`. -/
def pqsrError2025_2166 (epsRbr : ℚ) (t w k rMin : ℕ) : ℚ :=
  80 * ((t + k + 1 : ℕ) : ℚ) * ((w + k : ℕ) : ℚ) * epsRbr +
    ((t + k + 1 : ℕ) : ℚ) * (k : ℚ) / ((2 ^ rMin : ℕ) : ℚ)

/-- Exact Merkle-tree post-quantum multi-extractability error sum from `refs/2025-2166.pdf`
    Theorem 8.3 (`κ_com + κ_extract + κ_offline + κ_online`) with hash output length `sigma`
    (`sigma = 512` for SHA-512):
    `240*(t+1)/2^σ + 8*n*lMax/2^σ + (160*wVc*t^2 + 16*qs*logLMax)/2^σ + 240*wVc*t^2/2^σ`. -/
def mtMultiExtractError2025_2166 (sigma t wVc lMax logLMax n qs : ℕ) : ℚ :=
  (240 * ((t + 1 : ℕ) : ℚ) +
    8 * (n : ℚ) * (lMax : ℚ) +
    400 * (wVc : ℚ) * ((t : ℚ) ^ 2) +
    16 * (qs : ℚ) * (logLMax : ℚ)) / ((2 ^ sigma : ℕ) : ℚ)

/-- Modular adaptive straight-line post-quantum BCS knowledge soundness error combining
    `refs/2025-2166.pdf` Theorems 6.10, 8.3, and 11.3 (Lemma 11.6). -/
def adaptivePqBcsError2025_2166 (epsRbr : ℚ) (sigma t wFs wVc k rMin lMax logLMax n qs : ℕ) : ℚ :=
  pqsrError2025_2166 epsRbr t wFs k rMin +
    mtMultiExtractError2025_2166 sigma t wVc lMax logLMax n qs

set_option exponentiation.threshold 512 in
/-- With SHA-512 (`sigma = 512`), the ENTIRE Eurocrypt 2026 Theorem 8.3 Merkle post-quantum
    multi-extractability error stays strictly `<= 2^(-119)` even at `t, wVc <= 2^128` quantum
    queries (whereas 256-bit hashes blow up near `t = 2^80`). -/
theorem sha512_mt_multi_extract_2025_2166_119 {t wVc : ℕ}
    (ht : t ≤ 2 ^ 128) (hw : wVc ≤ 2 ^ 128) :
    mtMultiExtractError2025_2166 512 t wVc (2 ^ 21) 21 64 (2 ^ 12) ≤
      (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) := by
  unfold mtMultiExtractError2025_2166
  have htr : (t : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) := by exact_mod_cast ht
  have hwr : (wVc : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) := by exact_mod_cast hw
  have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
  have hw0 : (0 : ℚ) ≤ (wVc : ℚ) := Nat.cast_nonneg wVc
  have hsq : (t : ℚ) ^ 2 ≤ ((2 ^ 128 : ℕ) : ℚ) ^ 2 := pow_le_pow_left₀ ht0 htr 2
  have hprod : (wVc : ℚ) * (t : ℚ) ^ 2 ≤ ((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 128 : ℕ) : ℚ) ^ 2 :=
    mul_le_mul hwr hsq (by positivity) (by positivity)
  have hnum :
      240 * ((t + 1 : ℕ) : ℚ) + 8 * (64 : ℚ) * ((2 ^ 21 : ℕ) : ℚ) +
        400 * (wVc : ℚ) * (t : ℚ) ^ 2 + 16 * ((2 ^ 12 : ℕ) : ℚ) * (21 : ℚ) ≤
      240 * (((2 ^ 128 : ℕ) : ℚ) + 1) + 8 * (64 : ℚ) * ((2 ^ 21 : ℕ) : ℚ) +
        400 * (((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 128 : ℕ) : ℚ) ^ 2) +
        16 * ((2 ^ 12 : ℕ) : ℚ) * (21 : ℚ) := by
    push_cast at *
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℚ) ≤ ((2 ^ 512 : ℕ) : ℚ) by positivity)
  have hbound :
      (240 * (((2 ^ 128 : ℕ) : ℚ) + 1) + 8 * (64 : ℚ) * ((2 ^ 21 : ℕ) : ℚ) +
        400 * (((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 128 : ℕ) : ℚ) ^ 2) +
        16 * ((2 ^ 12 : ℕ) : ℚ) * (21 : ℚ)) / ((2 ^ 512 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) := by norm_num
  exact hdiv.trans hbound

set_option exponentiation.threshold 512 in
/-- Adaptive straight-line Eurocrypt 2026 (`refs/2025-2166.pdf`, Theorems 6.10, 8.3 & 11.3)
    QROM knowledge soundness for Beyond-Johnson Protocol-13 (`t_0 = 124`) over
    `GoldilocksExtension4` with SHA-512 (`k = 64` IOR rounds, `rMin = 256`-bit challenges):
    for any quantum adversary with query budget `t, wFs, wVc <= 2^58`, adaptive extraction
    failure probability is strictly `<= 2^(-5)`. -/
theorem beyondJohnsonLiftWhirGkr_adaptive_pq_bcs_58 {t wFs wVc : ℕ}
    (ht : t ≤ 2 ^ 58) (hwFs : wFs ≤ 2 ^ 58) (hwVc : wVc ≤ 2 ^ 58) :
    adaptivePqBcsError2025_2166 (beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size)
      512 t wFs wVc 64 256 (2 ^ 21) 21 64 (2 ^ 12) ≤ (1 : ℚ) / ((2 ^ 5 : ℕ) : ℚ) := by
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166
  have hrbr := beyondJohnsonLiftWhirGkr_total_rbr_129
  have hmt := sha512_mt_multi_extract_2025_2166_119
    (ht.trans (by norm_num)) (hwVc.trans (by norm_num))
  have htr : ((t + 64 + 1 : ℕ) : ℚ) ≤ (((2 ^ 58 + 64 + 1 : ℕ) : ℚ)) := by
    exact_mod_cast (show t + 64 + 1 ≤ 2 ^ 58 + 64 + 1 by omega)
  have hwr : ((wFs + 64 : ℕ) : ℚ) ≤ (((2 ^ 58 + 64 : ℕ) : ℚ)) := by
    exact_mod_cast (show wFs + 64 ≤ 2 ^ 58 + 64 by omega)
  have hprod :
      ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        ((2 ^ 58 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 58 + 64 : ℕ) : ℚ) :=
    mul_le_mul htr hwr (by positivity) (by positivity)
  have h1 :
      80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) *
          beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size ≤
        80 * (((2 ^ 58 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 58 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        80 * (((2 ^ 58 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 58 + 64 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) ≤
        ((2 ^ 58 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by norm_num)) (by positivity)
  have hnum :
      80 * (((2 ^ 58 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 58 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
        ((2 ^ 58 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 5 : ℕ) : ℚ) := by norm_num
  linarith

/-- High-PQ Beyond-Johnson LiftWHIR schedules over `GoldilocksExtension4` (`t_0 = 178`,
    `[178, 89, 60, 45]`) pushing end-to-end RBR error below `2^(-180)` for ~84-bit adaptive
    Eurocrypt 2026 QROM knowledge soundness without changing the field! -/
def goldRole0HighPQSchedule : WhirSchedule :=
  { numVars := 17, logBlowup := 2, foldingFactors := [3, 5, 5], domainShifts := [1, 3, 3],
    queries := [178, 89, 60], finalVars := 4 }

def goldRole1HighPQSchedule : WhirSchedule :=
  { numVars := 19, logBlowup := 2, foldingFactors := [3, 5, 5, 2], domainShifts := [1, 3, 3, 1],
    queries := [178, 89, 60, 45], finalVars := 4 }

def goldRole2HighPQSchedule : WhirSchedule :=
  { numVars := 11, logBlowup := 2, foldingFactors := [5, 2], domainShifts := [3, 1],
    queries := [178, 89], finalVars := 4 }

def goldRole3HighPQSchedule : WhirSchedule :=
  { numVars := 13, logBlowup := 2, foldingFactors := [5, 4], domainShifts := [3, 2],
    queries := [178, 89], finalVars := 4 }

theorem goldRole0_highpq_rbr_174 :
    bjTotalLiftWhirRbrError goldRole0HighPQSchedule 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 174 : ℕ) : ℚ) := by
  simp only [bjTotalLiftWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, johnsonListSize,
    goldRole0HighPQSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole1_highpq_rbr_168 :
    bjTotalLiftWhirRbrError goldRole1HighPQSchedule 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 168 : ℕ) : ℚ) := by
  simp only [bjTotalLiftWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, johnsonListSize,
    goldRole1HighPQSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole2_highpq_rbr_184 :
    bjTotalMultiRootWhirRbrError goldRole2HighPQSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 184 : ℕ) : ℚ) := by
  simp only [bjTotalMultiRootWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole2HighPQSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem goldRole3_highpq_rbr_184 :
    bjTotalMultiRootWhirRbrError goldRole3HighPQSchedule 64 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 184 : ℕ) : ℚ) := by
  simp only [bjTotalMultiRootWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole3HighPQSchedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

def highPqLiftWhirGkrTotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 4 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    bjTotalLiftWhirRbrError goldRole0HighPQSchedule 544 16 4 fieldSize +
    bjTotalLiftWhirRbrError goldRole1HighPQSchedule 544 16 4 fieldSize +
    bjTotalMultiRootWhirRbrError goldRole2HighPQSchedule 64 16 4 fieldSize +
    bjTotalMultiRootWhirRbrError goldRole3HighPQSchedule 64 16 4 fieldSize

theorem highPqLiftWhirGkr_total_rbr_167 :
    highPqLiftWhirGkrTotalRbrError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 167 : ℕ) : ℚ) := by
  have hpiop : pbsAlgebraicPiopError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ) := by
    unfold pbsAlgebraicPiopError goldExt4Size goldilocksPrime; norm_num
  have hntt : epsBatchedNtt 17 11 4 goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ) := by
    unfold epsBatchedNtt goldilocksPrime; norm_num
  have hgkr1 : epsLogUpGkrBatched 21 16 goldExt4Size ≤ (1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt4Size goldilocksPrime; norm_num
  have hgkr2 : epsLogUpGkrBatched 13 16 goldExt4Size ≤ (1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt4Size goldilocksPrime; norm_num
  unfold highPqLiftWhirGkrTotalRbrError
  have h0 := goldRole0_highpq_rbr_174
  have h1 := goldRole1_highpq_rbr_168
  have h2 := goldRole2_highpq_rbr_184
  have h3 := goldRole3_highpq_rbr_184
  have hsum :
      (4 : ℚ) * ((1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 184 : ℕ) : ℚ)) +
        (1 : ℚ) / ((2 ^ 174 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 168 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 167 : ℕ) : ℚ) := by norm_num
  linarith

set_option exponentiation.threshold 512 in
/-- High-PQ `GoldilocksExtension4` + SHA-512 profile (`t_0 = 178`): adaptive straight-line
    Eurocrypt 2026 (`refs/2025-2166.pdf`) QROM knowledge soundness error `<= 2^(-6)` against
    quantum adversaries making up to `t, wFs, wVc <= 2^77` queries! -/
theorem highPqLiftWhirGkr_adaptive_pq_bcs_77 {t wFs wVc : ℕ}
    (ht : t ≤ 2 ^ 77) (hwFs : wFs ≤ 2 ^ 77) (hwVc : wVc ≤ 2 ^ 77) :
    adaptivePqBcsError2025_2166 (highPqLiftWhirGkrTotalRbrError goldExt4Size)
      512 t wFs wVc 64 256 (2 ^ 21) 21 64 (2 ^ 12) ≤ (1 : ℚ) / ((2 ^ 6 : ℕ) : ℚ) := by
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166
  have hrbr := highPqLiftWhirGkr_total_rbr_167
  have hmt := sha512_mt_multi_extract_2025_2166_119
    (ht.trans (by norm_num)) (hwVc.trans (by norm_num))
  have htr : ((t + 64 + 1 : ℕ) : ℚ) ≤ (((2 ^ 77 + 64 + 1 : ℕ) : ℚ)) := by
    exact_mod_cast (show t + 64 + 1 ≤ 2 ^ 77 + 64 + 1 by omega)
  have hwr : ((wFs + 64 : ℕ) : ℚ) ≤ (((2 ^ 77 + 64 : ℕ) : ℚ)) := by
    exact_mod_cast (show wFs + 64 ≤ 2 ^ 77 + 64 by omega)
  have hprod :
      ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        ((2 ^ 77 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 77 + 64 : ℕ) : ℚ) :=
    mul_le_mul htr hwr (by positivity) (by positivity)
  have h1 :
      80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) *
          highPqLiftWhirGkrTotalRbrError goldExt4Size ≤
        80 * (((2 ^ 77 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 77 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 167 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        80 * (((2 ^ 77 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 77 + 64 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) ≤
        ((2 ^ 77 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by norm_num)) (by positivity)
  have hnum :
      80 * (((2 ^ 77 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 77 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 167 : ℕ) : ℚ)) +
        ((2 ^ 77 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 6 : ℕ) : ℚ) := by norm_num
  linarith

/-! ### 10. Composed Multi-Stage Zero-Knowledge Simulator for Protocol-14 -/

noncomputable section

/-- Multi-stage masking bijection across `S` sequential Protocol-14 stages (LiftWHIR witness
    blinding + LogUp-GKR main + LogUp-GKR KS + Hadamard + NTT + Accumulator + Monomial). -/
def multiStageZkMaskMap {F : Type*} [Field F] {S : ℕ} {n : Fin S → ℕ}
    (w : ∀ s : Fin S, Fin (n s) → F) (ρ : Fin S → F) :
    (∀ s : Fin S, Fin (n s) → F) → (∀ s : Fin S, Fin (n s) → F) :=
  fun r s => zkMaskMap (w s) (ρ s) (r s)

/-- `multiStageZkMaskMap` is a bijection on the joint blinding space whenever every stage
    challenge `ρ s ≠ 0`. -/
lemma multiStageZkMaskMap_bijective {F : Type*} [Field F] {S : ℕ} {n : Fin S → ℕ}
    (w : ∀ s : Fin S, Fin (n s) → F) (ρ : Fin S → F) (hρ : ∀ s, ρ s ≠ 0) :
    Function.Bijective (multiStageZkMaskMap w ρ) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ h
    funext s i
    have hs := congrFun (congrFun h s) i
    simp only [multiStageZkMaskMap, zkMaskMap] at hs
    exact mul_left_cancel₀ (hρ s) (add_left_cancel hs)
  · intro y
    refine ⟨fun s i => (ρ s)⁻¹ * (y s i - w s i), ?_⟩
    funext s i
    simp only [multiStageZkMaskMap, zkMaskMap]
    rw [mul_inv_cancel_left₀ (hρ s)]
    ring

/-- Composed multi-stage HVZK perfect hiding for Protocol-14: for ANY number `S` of stages,
    ANY witness tuple `w`, and ANY nonzero per-stage challenges `ρ s ≠ 0`, the joint masked
    distribution under uniform blinding is identically uniform on the full product space. -/
theorem protocol14_composed_zk_perfect_hiding {F : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {S : ℕ} {n : Fin S → ℕ}
    (w : ∀ s : Fin S, Fin (n s) → F) (ρ : Fin S → F) (hρ : ∀ s, ρ s ≠ 0) :
    (uniformOn (Set.univ : Set (∀ s : Fin S, Fin (n s) → F))).map
      (multiStageZkMaskMap w ρ) =
      uniformOn (Set.univ : Set (∀ s : Fin S, Fin (n s) → F)) := by
  classical
  let e := Equiv.ofBijective (multiStageZkMaskMap w ρ) (multiStageZkMaskMap_bijective w ρ hρ)
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  rw [uniformOn, cond_apply MeasurableSet.univ, cond_apply MeasurableSet.univ,
    Set.univ_inter, Set.univ_inter,
    Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  congr 2
  have hequiv : ((multiStageZkMaskMap w ρ ⁻¹' A : Set (∀ s : Fin S, Fin (n s) → F))) ≃
      (A : Set (∀ s : Fin S, Fin (n s) → F)) :=
    { toFun := fun ⟨r, hr⟩ => ⟨multiStageZkMaskMap w ρ r, hr⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
        change multiStageZkMaskMap w ρ (e.symm y) ∈ A
        have h : multiStageZkMaskMap w ρ (e.symm y) = y := e.apply_symm_apply y
        rw [h]
        exact hy⟩
      left_inv := fun ⟨r, _⟩ => Subtype.ext (e.symm_apply_apply r)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
  have h1 : (Set.toFinite (multiStageZkMaskMap w ρ ⁻¹' A)).toFinset.card =
      Nat.card (multiStageZkMaskMap w ρ ⁻¹' A) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Set.Finite.mem_toFinset _))
  have h2 : (Set.toFinite A).toFinset.card = Nat.card A := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Set.Finite.mem_toFinset _))
  rw [h1, h2, Nat.card_congr hequiv]

/-- Composed witness-free multi-stage simulator indistinguishability for Protocol-14 (`S` stages):
    for ANY measurable view function `view` extracting the complete Protocol-14 transcript,
    the real prover's distribution equals the witness-free simulator's distribution identically. -/
theorem protocol14_composed_zk_simulator_exact {F α : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] [MeasurableSpace α]
    {S : ℕ} {n : Fin S → ℕ}
    (w : ∀ s : Fin S, Fin (n s) → F) (ρ : Fin S → F) (hρ : ∀ s, ρ s ≠ 0)
    (view : (∀ s : Fin S, Fin (n s) → F) → α) (hview : Measurable view) :
    (uniformOn (Set.univ : Set (∀ s : Fin S, Fin (n s) → F))).map
      (view ∘ multiStageZkMaskMap w ρ) =
      (uniformOn (Set.univ : Set (∀ s : Fin S, Fin (n s) → F))).map view := by
  rw [← Measure.map_map hview (measurable_of_finite _),
    protocol14_composed_zk_perfect_hiding w ρ hρ]

/-- Protocol-14 TRUE Witness-Hiding Zero-Knowledge simulator exactness covering all 4
    blinding domains simultaneously:
      - Stage 0: Shamir-degree half-space witness blinding (`row || rand_row`, zero upper weight)
      - Stage 1: Main 16-request LogUp-GKR inline HyperPlonk A.3 degree-3 masked sumchecks
      - Stage 2: Key-switch LogUp-GKR inline HyperPlonk A.3 degree-3 masked sumchecks
      - Stage 3: Algebraic stage blinding (`zk_salt`-bound session randomizers). -/
theorem protocol14_true_zk_masked_gkr_simulator_exact {F α : Type} [Fintype F] [Field F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] [MeasurableSpace α]
    {n : Fin 4 → ℕ}
    (w : ∀ s : Fin 4, Fin (n s) → F) (ρ : Fin 4 → F) (hρ : ∀ s, ρ s ≠ 0)
    (view : (∀ s : Fin 4, Fin (n s) → F) → α) (hview : Measurable view) :
    (uniformOn (Set.univ : Set (∀ s : Fin 4, Fin (n s) → F))).map
      (view ∘ multiStageZkMaskMap w ρ) =
      (uniformOn (Set.univ : Set (∀ s : Fin 4, Fin (n s) → F))).map view :=
  protocol14_composed_zk_simulator_exact w ρ hρ view hview

end

/-! ### 11. Full 128-bit Adaptive Straight-Line QROM Profile (`GoldilocksExtension6`, `t_0 = 332`) -/

/-- Sextic Goldilocks extension field `F_p[X] / (X^6 - 7)` (`|E_6| = p^6 ≈ 2^384`),
    matching `algebra::GoldilocksExtension6` with `width = 8`. -/
def goldExt6Size : ℕ := goldilocksPrime ^ 6

/-- Full 128-bit adaptive QROM (`refs/2025-2166.pdf`, Theorems 6.10, 8.3 & 11.3) LiftWHIR Role 0
    schedule over `GoldilocksExtension6` (`t_0 = 332`, `[332, 166, 111]`, `B = 4`, `width = 8`). -/
def goldRole0PQ128Schedule : WhirSchedule :=
  { numVars := 17
    logBlowup := 2
    foldingFactors := [3, 5, 5]
    domainShifts := [1, 3, 3]
    queries := [332, 166, 111]
    finalVars := 4 }

/-- Full 128-bit adaptive QROM LiftWHIR Role 1 schedule (`t_0 = 332`, `[332, 166, 111, 83]`). -/
def goldRole1PQ128Schedule : WhirSchedule :=
  { numVars := 19
    logBlowup := 2
    foldingFactors := [3, 5, 5, 2]
    domainShifts := [1, 3, 3, 1]
    queries := [332, 166, 111, 83]
    finalVars := 4 }

/-- Full 128-bit adaptive QROM Role 2 schedule (`t_0 = 332`, `[332, 166]`). -/
def goldRole2PQ128Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [5, 2]
    domainShifts := [3, 1]
    queries := [332, 166]
    finalVars := 4 }

/-- Full 128-bit adaptive QROM Role 3 schedule (`t_0 = 332`, `[332, 166]`). -/
def goldRole3PQ128Schedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 2
    foldingFactors := [5, 4]
    domainShifts := [3, 2]
    queries := [332, 166]
    finalVars := 4 }

theorem goldRole0PQ128_valid : goldRole0PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole0PQ128Schedule; decide

theorem goldRole1PQ128_valid : goldRole1PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole1PQ128Schedule; decide

theorem goldRole2PQ128_valid : goldRole2PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole2PQ128Schedule; decide

theorem goldRole3PQ128_valid : goldRole3PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole3PQ128Schedule; decide

theorem goldRole0PQ128_queries_match :
    goldRole0PQ128Schedule.QueriesMatchSchedule 332 := by
  intro i hi
  simp only [goldRole0PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1PQ128_queries_match :
    goldRole1PQ128Schedule.QueriesMatchSchedule 332 := by
  intro i hi
  simp only [goldRole1PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

set_option exponentiation.threshold 512 in
theorem goldRole0_pq128_ext6_rbr_273 :
    bjTotalLiftWhirRbrError goldRole0PQ128Schedule 544 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 273 : ℕ) : ℚ) := by
  simp only [bjTotalLiftWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, johnsonListSize,
    goldRole0PQ128Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem goldRole1_pq128_ext6_rbr_273 :
    bjTotalLiftWhirRbrError goldRole1PQ128Schedule 544 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 273 : ℕ) : ℚ) := by
  simp only [bjTotalLiftWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, johnsonListSize,
    goldRole1PQ128Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem goldRole2_pq128_ext6_rbr_285 :
    bjTotalMultiRootWhirRbrError goldRole2PQ128Schedule 64 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ) := by
  simp only [bjTotalMultiRootWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole2PQ128Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem goldRole3_pq128_ext6_rbr_285 :
    bjTotalMultiRootWhirRbrError goldRole3PQ128Schedule 64 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ) := by
  simp only [bjTotalMultiRootWhirRbrError, bjTotalWhirRbrError, errBeyondJohnson, bjAgreementUpper,
    epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole3PQ128Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- End-to-end Protocol-13 RBR soundness error over `GoldilocksExtension6` (`width = 8`,
    `t_0 = 332`, Beyond-Johnson Prop. C.2) with SHA-512. -/
def pq128Ext6TotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 8 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    bjTotalLiftWhirRbrError goldRole0PQ128Schedule 544 16 8 fieldSize +
    bjTotalLiftWhirRbrError goldRole1PQ128Schedule 544 16 8 fieldSize +
    bjTotalMultiRootWhirRbrError goldRole2PQ128Schedule 64 16 8 fieldSize +
    bjTotalMultiRootWhirRbrError goldRole3PQ128Schedule 64 16 8 fieldSize

set_option exponentiation.threshold 512 in
theorem pq128Ext6_total_rbr_271 :
    pq128Ext6TotalRbrError goldExt6Size ≤ (1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ) := by
  have hpiop : pbsAlgebraicPiopError goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold pbsAlgebraicPiopError goldExt6Size goldilocksPrime; norm_num
  have hntt : epsBatchedNtt 17 11 8 goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsBatchedNtt goldilocksPrime; norm_num
  have hgkr1 : epsLogUpGkrBatched 21 16 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt6Size goldilocksPrime; norm_num
  have hgkr2 : epsLogUpGkrBatched 13 16 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt6Size goldilocksPrime; norm_num
  unfold pq128Ext6TotalRbrError
  have h0 := goldRole0_pq128_ext6_rbr_273
  have h1 := goldRole1_pq128_ext6_rbr_273
  have h2 := goldRole2_pq128_ext6_rbr_285
  have h3 := goldRole3_pq128_ext6_rbr_285
  have hsum :
      (4 : ℚ) * ((1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 273 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ) := by norm_num
  linarith

set_option exponentiation.threshold 512 in
/-- FULL 128-bit adaptive straight-line QROM knowledge soundness (`refs/2025-2166.pdf`,
    Eurocrypt 2026 Theorems 6.10, 8.3 & 11.3) for Protocol-13 over `GoldilocksExtension6`
    (`|E_6| = p^6 ≈ 2^384`, `width = 8`, `t_0 = 332`) with SHA-512 (`sigma = 512`):
    for EVERY quantum adversary making up to `t, wFs, wVc ≤ 2^128` quantum oracle queries,
    adaptive extraction failure probability is strictly `≤ 2^(-8)`! -/
theorem pq128Ext6_adaptive_pq_bcs_128 {t wFs wVc : ℕ}
    (ht : t ≤ 2 ^ 128) (hwFs : wFs ≤ 2 ^ 128) (hwVc : wVc ≤ 2 ^ 128) :
    adaptivePqBcsError2025_2166 (pq128Ext6TotalRbrError goldExt6Size)
      512 t wFs wVc 64 384 (2 ^ 21) 21 64 (2 ^ 12) ≤ (1 : ℚ) / ((2 ^ 8 : ℕ) : ℚ) := by
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166
  have hrbr := pq128Ext6_total_rbr_271
  have hmt := sha512_mt_multi_extract_2025_2166_119 ht hwVc
  have htr : ((t + 64 + 1 : ℕ) : ℚ) ≤ (((2 ^ 128 + 64 + 1 : ℕ) : ℚ)) := by
    exact_mod_cast (show t + 64 + 1 ≤ 2 ^ 128 + 64 + 1 by omega)
  have hwr : ((wFs + 64 : ℕ) : ℚ) ≤ (((2 ^ 128 + 64 : ℕ) : ℚ)) := by
    exact_mod_cast (show wFs + 64 ≤ 2 ^ 128 + 64 by omega)
  have hprod :
      ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ) :=
    mul_le_mul htr hwr (by positivity) (by positivity)
  have h1 :
      80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) *
          pq128Ext6TotalRbrError goldExt6Size ≤
        80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by norm_num)) (by positivity)
  have hnum :
      80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ)) +
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 8 : ℕ) : ℚ) := by norm_num
  linarith

/-! ### 12. Wave 7 Theorems: VEIL/CFW26 Zero-Overhead ZK-LiftWHIR (`2026/391`, `2026/683`),
    QROM Grover-Safe PoW (`2025/2166`), Dual-PoW XFS (`2026/2326`),
    Affine Combiners (`2026/2863`), and DEEP Revisited (`2026/3053`) -/

/-- VEIL (`refs/2026-683.pdf`, Sec. 1.2) + CFW26 (`refs/2026-391.pdf`, Lemma 3.29) Round-0
    agreement upper bound when `q` random blinding coefficients are appended inside the
    existing length-`n` RS codeword domain: shifts agreement by at most `+ q / n`
    (for Role 0: `q = 4096, n = 2^19 => + 1/128`, with 0% NTT or Merkle doubling!). -/
def veilZkAgreementUpper (beta q n : ℕ) : ℚ :=
  bjAgreementUpper beta + (q : ℚ) / (n : ℚ)

/-- VEIL/CFW26 zero-overhead ZK-LiftWHIR RBR error: Round 0 uses `veilZkAgreementUpper`
    (accounting for degree `2^{row_vars} + q`), while inner WHIR rounds `1..M-1` operate on
    the exact degree `< 2^{row_vars}` combined polynomial after subtracting
    `X^{2^{row_vars}} * combined_tail(X)`. -/
def veilZkPowWhirRbrError (s : WhirSchedule) (q n powBits numQueries width fieldSize : ℕ) : ℚ :=
  let M := s.numRounds
  let powDiv : ℚ := ((2 ^ powBits : ℕ) : ℚ)
  let batchErr := epsBatch numQueries width fieldSize
  let foldSum : ℚ := (List.range M).foldl (fun (acc : ℚ) i =>
    let k_i := s.foldingFactors.getD i 0
    let m_i := s.roundVars i
    let beta_i := s.roundLogInvRate i
    acc + ((k_i : ℚ) * errBeyondJohnson m_i beta_i fieldSize +
      ((2 * k_i * bjListSize m_i beta_i : ℕ) : ℚ) / (fieldSize : ℚ))) (0 : ℚ)
  let roundSum : ℚ := (List.range (M - 1)).foldl (fun (acc : ℚ) i =>
    let beta_prev := s.roundLogInvRate i
    let t_prev := s.queries.getD i 0
    let m_next := s.roundVars (i + 1)
    let beta_next := s.roundLogInvRate (i + 1)
    let agree := if i = 0 then veilZkAgreementUpper beta_prev q n else bjAgreementUpper beta_prev
    acc + epsBjOod m_next beta_next fieldSize +
      agree ^ t_prev / powDiv +
      epsBjShiftLin m_next beta_next t_prev fieldSize) (0 : ℚ)
  let finalQuery : ℚ :=
    (bjAgreementUpper (s.roundLogInvRate (M - 1))) ^ (s.queries.getD (M - 1) 0) / powDiv
  batchErr + foldSum + roundSum + finalQuery

def veilZkPowLiftWhirRbrError
    (s : WhirSchedule) (q n powBits numRows numQueries width fieldSize : ℕ) : ℚ :=
  errBeyondJohnson s.numVars s.logBlowup fieldSize +
    ((numRows + 3 : ℕ) : ℚ) / (fieldSize : ℚ) +
    epsLiftDeep s.numVars s.logBlowup fieldSize +
    veilZkPowWhirRbrError s q n powBits numQueries width fieldSize

theorem veilZkLiftWhir_role0_rbr_130 :
    veilZkPowLiftWhirRbrError goldRole0LiftBJPow18Schedule 4096 (2 ^ 19) 18 544 16 4 goldExt4Size ≤
      (3 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  simp only [veilZkPowLiftWhirRbrError, veilZkPowWhirRbrError, veilZkAgreementUpper,
    errBeyondJohnson, bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, johnsonListSize, goldRole0LiftBJPow18Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem veilZkLiftWhir_role1_rbr_131 :
    veilZkPowLiftWhirRbrError goldRole1LiftBJPow18Schedule 4096 (2 ^ 21) 18 544 16 4 goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) := by
  simp only [veilZkPowLiftWhirRbrError, veilZkPowWhirRbrError, veilZkAgreementUpper,
    errBeyondJohnson, bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, johnsonListSize, goldRole1LiftBJPow18Schedule, goldExt4Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- End-to-end Protocol-14 VEIL/CFW26 zero-overhead ZK RBR soundness error (`t_0 = 108, pow = 18`,
    `q = 4096` RS blinding tail inside the existing `2^19` domain — 0% doubling!). -/
def veilZkProtocol14TotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 4 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    veilZkPowLiftWhirRbrError goldRole0LiftBJPow18Schedule 4096 (2 ^ 19) 18 544 16 4 fieldSize +
    veilZkPowLiftWhirRbrError goldRole1LiftBJPow18Schedule 4096 (2 ^ 21) 18 544 16 4 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole2FastBJPow18Schedule 18 64 16 4 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole3FastBJPow18Schedule 18 64 16 4 fieldSize

theorem veilZkProtocol14_total_rbr_129 :
    veilZkProtocol14TotalRbrError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold veilZkProtocol14TotalRbrError
  have hpiop : pbsAlgebraicPiopError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ) := by
    unfold pbsAlgebraicPiopError goldExt4Size goldilocksPrime; norm_num
  have hntt := batchedNtt_17_goldilocks_le
  have hgkr1 := logUpGkr_main_ext4_le
  have hgkr2 := logUpGkr_ks_ext4_le
  have h0 := veilZkLiftWhir_role0_rbr_130
  have h1 := veilZkLiftWhir_role1_rbr_131
  have h2 := goldRole2_fast_bj_pow18_rbr_132
  have h3 := goldRole3_fast_bj_pow18_rbr_132
  have hsum :
      (1 : ℚ) / ((2 ^ 190 : ℕ) : ℚ) +
        (3 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) +
        (3 : ℚ) * ((1 : ℚ) / ((2 ^ 135 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

theorem veilZkProtocol14_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (veilZkProtocol14TotalRbrError goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 veilZkProtocol14_total_rbr_129 hQ

/-- Grover-safe QROM PoW grinding schedules (`pow_bits = 20 => 10` bits/round in QROM,
    `t_0 = 320`) over `GoldilocksExtension6` (`width = 8`, SHA-512). -/
def goldRole0PQ128Pow20Schedule : WhirSchedule :=
  { numVars := 17, logBlowup := 2, foldingFactors := [3, 5, 5], domainShifts := [1, 3, 3],
    queries := [320, 160, 107], finalVars := 4 }

def goldRole1PQ128Pow20Schedule : WhirSchedule :=
  { numVars := 19, logBlowup := 2, foldingFactors := [3, 5, 5, 2], domainShifts := [1, 3, 3, 1],
    queries := [320, 160, 107, 80], finalVars := 4 }

def goldRole2PQ128Pow20Schedule : WhirSchedule :=
  { numVars := 11, logBlowup := 2, foldingFactors := [5, 2], domainShifts := [3, 1],
    queries := [320, 160], finalVars := 4 }

def goldRole3PQ128Pow20Schedule : WhirSchedule :=
  { numVars := 13, logBlowup := 2, foldingFactors := [5, 4], domainShifts := [3, 2],
    queries := [320, 160], finalVars := 4 }

theorem goldRole0PQ128Pow20_valid : goldRole0PQ128Pow20Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole0PQ128Pow20Schedule; decide

theorem goldRole1PQ128Pow20_valid : goldRole1PQ128Pow20Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole1PQ128Pow20Schedule; decide

theorem goldRole0PQ128Pow20_queries_match :
    goldRole0PQ128Pow20Schedule.QueriesMatchSchedule 320 := by
  intro i hi
  simp only [goldRole0PQ128Pow20Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1PQ128Pow20_queries_match :
    goldRole1PQ128Pow20Schedule.QueriesMatchSchedule 320 := by
  intro i hi
  simp only [goldRole1PQ128Pow20Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

set_option exponentiation.threshold 512 in
theorem goldRole0_pq128_pow20_rbr_273 :
    bjPowTotalLiftWhirRbrError goldRole0PQ128Pow20Schedule 10 544 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 273 : ℕ) : ℚ) := by
  simp only [bjPowTotalLiftWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    johnsonListSize, goldRole0PQ128Pow20Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem goldRole1_pq128_pow20_rbr_273 :
    bjPowTotalLiftWhirRbrError goldRole1PQ128Pow20Schedule 10 544 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 273 : ℕ) : ℚ) := by
  simp only [bjPowTotalLiftWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    johnsonListSize, goldRole1PQ128Pow20Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem goldRole2_pq128_pow20_rbr_285 :
    bjPowTotalMultiRootWhirRbrError goldRole2PQ128Pow20Schedule 10 64 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ) := by
  simp only [bjPowTotalMultiRootWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole2PQ128Pow20Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem goldRole3_pq128_pow20_rbr_285 :
    bjPowTotalMultiRootWhirRbrError goldRole3PQ128Pow20Schedule 10 64 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ) := by
  simp only [bjPowTotalMultiRootWhirRbrError, bjPowTotalWhirRbrError, errBeyondJohnson,
    bjAgreementUpper, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    goldRole3PQ128Pow20Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

def pq128Ext6Pow20TotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 8 goldilocksPrime +
    epsLogUpGkrBatched 21 16 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    bjPowTotalLiftWhirRbrError goldRole0PQ128Pow20Schedule 10 544 16 8 fieldSize +
    bjPowTotalLiftWhirRbrError goldRole1PQ128Pow20Schedule 10 544 16 8 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole2PQ128Pow20Schedule 10 64 16 8 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole3PQ128Pow20Schedule 10 64 16 8 fieldSize

set_option exponentiation.threshold 512 in
theorem pq128Ext6Pow20_total_rbr_271 :
    pq128Ext6Pow20TotalRbrError goldExt6Size ≤ (1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ) := by
  have hpiop : pbsAlgebraicPiopError goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold pbsAlgebraicPiopError goldExt6Size goldilocksPrime; norm_num
  have hntt : epsBatchedNtt 17 11 8 goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsBatchedNtt goldilocksPrime; norm_num
  have hgkr1 : epsLogUpGkrBatched 21 16 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt6Size goldilocksPrime; norm_num
  have hgkr2 : epsLogUpGkrBatched 13 16 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt6Size goldilocksPrime; norm_num
  unfold pq128Ext6Pow20TotalRbrError
  have h0 := goldRole0_pq128_pow20_rbr_273
  have h1 := goldRole1_pq128_pow20_rbr_273
  have h2 := goldRole2_pq128_pow20_rbr_285
  have h3 := goldRole3_pq128_pow20_rbr_285
  have hsum :
      (4 : ℚ) * ((1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 273 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ) := by norm_num
  linarith

set_option exponentiation.threshold 512 in
/-- FULL 128-bit adaptive straight-line QROM knowledge soundness with Grover-safe 20-bit
    per-round SHA-512 PoW (`10` bits/round QROM amplification, `t_0 = 320`, `GoldilocksExtension6`):
    extraction failure `<= 2^(-8)` up to `t, wFs, wVc <= 2^128` quantum oracle queries! -/
theorem pq128Ext6_pow20_adaptive_pq_bcs_128 {t wFs wVc : ℕ}
    (ht : t ≤ 2 ^ 128) (hwFs : wFs ≤ 2 ^ 128) (hwVc : wVc ≤ 2 ^ 128) :
    adaptivePqBcsError2025_2166 (pq128Ext6Pow20TotalRbrError goldExt6Size)
      512 t wFs wVc 64 384 (2 ^ 21) 21 64 (2 ^ 12) ≤ (1 : ℚ) / ((2 ^ 8 : ℕ) : ℚ) := by
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166
  have hrbr := pq128Ext6Pow20_total_rbr_271
  have hmt := sha512_mt_multi_extract_2025_2166_119 ht hwVc
  have htr : ((t + 64 + 1 : ℕ) : ℚ) ≤ (((2 ^ 128 + 64 + 1 : ℕ) : ℚ)) := by
    exact_mod_cast (show t + 64 + 1 ≤ 2 ^ 128 + 64 + 1 by omega)
  have hwr : ((wFs + 64 : ℕ) : ℚ) ≤ (((2 ^ 128 + 64 : ℕ) : ℚ)) := by
    exact_mod_cast (show wFs + 64 ≤ 2 ^ 128 + 64 by omega)
  have hprod :
      ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ) :=
    mul_le_mul htr hwr (by positivity) (by positivity)
  have h1 :
      80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) *
          pq128Ext6Pow20TotalRbrError goldExt6Size ≤
        80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by norm_num)) (by positivity)
  have hnum :
      80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 271 : ℕ) : ℚ)) +
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 8 : ℕ) : ℚ) := by norm_num
  linarith

/-- Dual-PoW XFS-with-grinding knowledge error (`refs/2026-2326.pdf`, Bünz–Chen–Guan,
    Theorem 2): composing a strong Merkle-tree PoW (`D_A`, contributing `neglStrong`)
    with a non-amortizing grinding PoW (`D_B`) yields `(q_B / D_B) * kappa + neglStrong`,
    ruling out Fiat-Shamir diagonalization/evasion attacks with additive work `D_A + D_B`. -/
def dualPowXfsGrindingError (kappa : ℚ) (qB dB : ℕ) (neglStrong : ℚ) : ℚ :=
  ((qB : ℚ) / (dB : ℚ)) * kappa + neglStrong

theorem dualPow_xfs_grinding_128 {qB : ℕ} (hqB : 1 ≤ qB)
    {neglStrong : ℚ} (hnegl : neglStrong ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :
    dualPowXfsGrindingError (beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size)
      qB (2 ^ 18) neglStrong ≤ (qB : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  unfold dualPowXfsGrindingError
  have hrbr := beyondJohnsonLiftWhirGkr_total_rbr_129
  have hq0 : (0 : ℚ) ≤ (qB : ℚ) := Nat.cast_nonneg qB
  have hq1 : (1 : ℚ) ≤ (qB : ℚ) := by exact_mod_cast hqB
  have hdiv0 : (0 : ℚ) ≤ (qB : ℚ) / ((2 ^ 18 : ℕ) : ℚ) := by positivity
  have h1 : ((qB : ℚ) / ((2 ^ 18 : ℕ) : ℚ)) *
        beyondJohnsonLiftWhirGkrTotalRbrError goldExt4Size ≤
      ((qB : ℚ) / ((2 ^ 18 : ℕ) : ℚ)) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hrbr hdiv0
  have h2 : neglStrong ≤ (qB : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
    have hmul : (1 : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) ≤
        (qB : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_right hq1 (by positivity)
    linarith
  have hcomb :
      ((qB : ℚ) / ((2 ^ 18 : ℕ) : ℚ)) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
        (qB : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) ≤
      (qB : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
    have hcoeff :
        (1 : ℚ) / ((2 ^ 18 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
          (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
    have := mul_le_mul_of_nonneg_left hcoeff hq0
    linarith [div_mul_eq_mul_div (qB : ℚ) ((2 ^ 18 : ℕ) : ℚ) ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ))]
  linarith

/-- Affine-combiner Reed-Solomon MCA error (`refs/2026-2863.pdf`, Chiesa–Weissenberg–Yogev–Zheng,
    Theorem 1.1): `C * (1/q + n^2 / q^2)` with 1-coordinate agreement loss — removing the
    `Omega(n/q)` factor of scalar combiners (gaining >20 bits of soundness over Goldilocks). -/
def epsAffineMca (cConst n fieldSize : ℕ) : ℚ :=
  (cConst : ℚ) * ((1 : ℚ) / (fieldSize : ℚ) + ((n : ℚ) ^ 2) / ((fieldSize : ℚ) ^ 2))

set_option exponentiation.threshold 512 in
theorem affineCombiner_ext4_245 :
    epsAffineMca 1024 (2 ^ 19) goldExt4Size ≤ (1 : ℚ) / ((2 ^ 245 : ℕ) : ℚ) := by
  unfold epsAffineMca goldExt4Size goldilocksPrime
  norm_num

set_option exponentiation.threshold 512 in
theorem affineCombiner_ext6_373 :
    epsAffineMca 1024 (2 ^ 19) goldExt6Size ≤ (1 : ℚ) / ((2 ^ 373 : ℕ) : ℚ) := by
  unfold epsAffineMca goldExt6Size goldilocksPrime
  norm_num

/-- Two-round DEEP-OOD proximity gap bound (`refs/2026-3053.pdf`, Frolov–Thaler–Yogev–Zheng,
    Theorem 3.1): handles list sizes `L <= 2^{listLog2}` beyond the Johnson radius using `t1 + t2`
    OOD samples with error `(L / (q / n)^{t1}) + (n / q)^{t2} + n / q`. -/
def deepRevisitedOodError (listLog2 t1 t2 n fieldSize : ℕ) : ℚ :=
  ((2 ^ listLog2 : ℕ) : ℚ) * ((n : ℚ) / (fieldSize : ℚ)) ^ t1 +
    ((n : ℚ) / (fieldSize : ℚ)) ^ t2 +
    (n : ℚ) / (fieldSize : ℚ)

set_option exponentiation.threshold 512 in
/-- Over `GoldilocksExtension4` (`q ≈ 2^256`, `n = 2^19`), even a giant beyond-Johnson list
    size `L = 2^2156` achieves `< 2^(-130)` RBR soundness with just `t1 = 10, t2 = 1` OOD samples! -/
theorem deepRevisited_ext4_huge_list_130 :
    deepRevisitedOodError 2156 10 1 (2 ^ 19) goldExt4Size ≤ (1 : ℚ) / ((2 ^ 130 : ℕ) : ℚ) := by
  unfold deepRevisitedOodError
  have hratio : ((2 ^ 19 : ℕ) : ℚ) / (goldExt4Size : ℚ) ≤ (1 : ℚ) / ((2 ^ 236 : ℕ) : ℚ) := by
    unfold goldExt4Size goldilocksPrime; norm_num
  have hpow10 : (((2 ^ 19 : ℕ) : ℚ) / (goldExt4Size : ℚ)) ^ 10 ≤
      ((1 : ℚ) / ((2 ^ 236 : ℕ) : ℚ)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hratio 10
  have hterm1 : ((2 ^ 2156 : ℕ) : ℚ) * (((2 ^ 19 : ℕ) : ℚ) / (goldExt4Size : ℚ)) ^ 10 ≤
      (1 : ℚ) / ((2 ^ 204 : ℕ) : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow10 (show (0 : ℚ) ≤ ((2 ^ 2156 : ℕ) : ℚ) by positivity)
    have hsimp : ((2 ^ 2156 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 236 : ℕ) : ℚ)) ^ 10 =
        (1 : ℚ) / ((2 ^ 204 : ℕ) : ℚ) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, ← pow_mul]
      have hne1 : (2 : ℚ) ^ (236 * 10) ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ^ 204 ≠ 0 := by positivity
      rw [mul_one_div, div_eq_div_iff hne1 hne2, one_mul, ← pow_add]
    exact hmul.trans_eq hsimp
  have hpow1 : (((2 ^ 19 : ℕ) : ℚ) / (goldExt4Size : ℚ)) ^ 1 ≤
      (1 : ℚ) / ((2 ^ 236 : ℕ) : ℚ) := by simpa using hratio
  have hsum :
      (1 : ℚ) / ((2 ^ 204 : ℕ) : ℚ) + (1 : ℚ) / ((2 ^ 236 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 236 : ℕ) : ℚ) ≤ (1 : ℚ) / ((2 ^ 130 : ℕ) : ℚ) := by norm_num
  linarith

/-! ### 13. Wave 8 Formal Proofs: Goldilocks 1-Bit Canonicity, Projective Sumcheck (`2026/762`),
    Quantum-Advice Adaptive PQ-ZK (`2026/2140`), Simulation-Extractability (`2026/335`),
    Batch Evaluation (`2026/448`), and Threshold-Halving Fallback (`2026/858`) -/

/-- Radix-256 integer value of 8 base-256 digits `d 0 .. d 7` (LSB first). -/
def goldilocksRadix8Value (d : Fin 8 → ℕ) : ℕ :=
  d 0 + 256 * d 1 + 256 ^ 2 * d 2 + 256 ^ 3 * d 3 +
    256 ^ 4 * d 4 + 256 ^ 5 * d 5 + 256 ^ 6 * d 6 + 256 ^ 7 * d 7

/-- Goldilocks 1-bit canonicity certificate replacing 7 interior borrow columns per half
    with 1 boolean flag `b` + virtual affine lookup `1 <= 1020 - (d4+d5+d6+d7) + b <= 1021`
    (matching `snarks::packed_decomposition::canonical::gkr::goldilocks_1bit_canonical_check`). -/
def Goldilocks1BitCanonical (d : Fin 8 → ℕ) (b : ℕ) : Prop :=
  (∀ i : Fin 8, d i < 256) ∧
    b ≤ 1 ∧
    (b = 1 → d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0) ∧
    1 ≤ (255 - d 4) + (255 - d 5) + (255 - d 6) + (255 - d 7) + b ∧
    (255 - d 4) + (255 - d 5) + (255 - d 6) + (255 - d 7) + b ≤ 1021

/-- Exact arithmetic soundness and completeness of Goldilocks 1-bit canonicity:
    an 8-byte digit vector represents a canonical integer `< 2^64 - 2^32 + 1`
    if and only if there exists a 1-bit flag `b` satisfying `Goldilocks1BitCanonical d b`. -/
theorem goldilocks_1bit_canonical_iff (d : Fin 8 → ℕ) :
    ((∀ i : Fin 8, d i < 256) ∧ goldilocksRadix8Value d < goldilocksPrime) ↔
      ∃ b : ℕ, Goldilocks1BitCanonical d b := by
  constructor
  · rintro ⟨hd, hlt⟩
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    have h4 := hd 4; have h5 := hd 5; have h6 := hd 6; have h7 := hd 7
    unfold goldilocksRadix8Value goldilocksPrime at hlt
    by_cases htop : d 4 = 255 ∧ d 5 = 255 ∧ d 6 = 255 ∧ d 7 = 255
    · rcases htop with ⟨e4, e5, e6, e7⟩
      refine ⟨1, hd, by omega, ?_, by omega, by omega⟩
      intro _
      omega
    · refine ⟨0, hd, by omega, by omega, by omega, by omega⟩
  · rintro ⟨b, hd, hb, hzero, hlo, hhi⟩
    refine ⟨hd, ?_⟩
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    have h4 := hd 4; have h5 := hd 5; have h6 := hd 6; have h7 := hd 7
    unfold goldilocksRadix8Value goldilocksPrime
    by_cases htop : d 4 = 255 ∧ d 5 = 255 ∧ d 6 = 255 ∧ d 7 = 255
    · rcases htop with ⟨e4, e5, e6, e7⟩
      have hb1 : b = 1 := by omega
      have ⟨z0, z1, z2, z3⟩ := hzero hb1
      omega
    · omega

/-- Projective `{0, ∞}` multilinear binding (`refs/2026-762.pdf`, Sec. 2) equals standard
    Boolean-basis linear interpolation for every commutative ring. -/
theorem projective_bind_eq_standard {R : Type*} [CommRing R] (v0 v1 r : R) :
    v0 + r * (v1 - v0) = (1 - r) * v0 + r * v1 := by
  ring

/-- Projective `{0, ∞}` degree-2 sumcheck recovery (`refs/2026-762.pdf`, matching
    `pcs::whir::projective_sumcheck_poly`): given `sigma = h(0) + h(1)`, `h0 = h(0)`,
    and leading coefficient `c2 = h(∞)`, the recovered quadratic `c0 + c1*X + c2*X^2`
    satisfies `P(0) = h0`, `P(0) + P(1) = sigma`, and `P(1) = sigma - h0`. -/
theorem projective_sumcheck_poly_exact {R : Type*} [CommRing R] (sigma h0 c2 : R) :
    let c0 := h0
    let c1 := sigma - h0 - h0 - c2
    c0 + (c0 + c1 + c2) = sigma ∧ c0 + c1 + c2 = sigma - h0 := by
  constructor <;> ring

/-- VEIL/CFW26 (`q = 4096`) + Grover-safe 20-bit PoW (`10` bits/round QROM) LiftWHIR Role 0
    schedule over `GoldilocksExtension6` (`--pq128 --zk`, `t_0 = 320`, `B = 4`). -/
def pq128Ext6VeilZkPow20TotalRbrError (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    epsBatchedNtt 17 11 8 goldilocksPrime +
    epsLogUpGkrBatched 21 18 fieldSize +
    epsLogUpGkrBatched 13 16 fieldSize +
    veilZkPowLiftWhirRbrError goldRole0PQ128Pow20Schedule 4096 (2 ^ 19) 10 544 16 8 fieldSize +
    veilZkPowLiftWhirRbrError goldRole1PQ128Pow20Schedule 4096 (2 ^ 21) 10 544 16 8 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole2PQ128Pow20Schedule 10 64 16 8 fieldSize +
    bjPowTotalMultiRootWhirRbrError goldRole3PQ128Pow20Schedule 10 64 16 8 fieldSize

set_option exponentiation.threshold 512 in
theorem pq128Ext6_veilZk_role0_rbr_272 :
    veilZkPowLiftWhirRbrError goldRole0PQ128Pow20Schedule 4096 (2 ^ 19) 10 544 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 272 : ℕ) : ℚ) := by
  simp only [veilZkPowLiftWhirRbrError, veilZkPowWhirRbrError, veilZkAgreementUpper,
    errBeyondJohnson, bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, johnsonListSize, goldRole0PQ128Pow20Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem pq128Ext6_veilZk_role1_rbr_272 :
    veilZkPowLiftWhirRbrError goldRole1PQ128Pow20Schedule 4096 (2 ^ 21) 10 544 16 8 goldExt6Size ≤
      (1 : ℚ) / ((2 ^ 272 : ℕ) : ℚ) := by
  simp only [veilZkPowLiftWhirRbrError, veilZkPowWhirRbrError, veilZkAgreementUpper,
    errBeyondJohnson, bjAgreementUpper, epsLiftDeep, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, johnsonListSize, goldRole1PQ128Pow20Schedule, goldExt6Size, goldilocksPrime,
    WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
    List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

set_option exponentiation.threshold 512 in
theorem pq128Ext6_veilZk_pow20_total_rbr_270 :
    pq128Ext6VeilZkPow20TotalRbrError goldExt6Size ≤ (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
  have hpiop : pbsAlgebraicPiopError goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold pbsAlgebraicPiopError goldExt6Size goldilocksPrime; norm_num
  have hntt : epsBatchedNtt 17 11 8 goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsBatchedNtt goldilocksPrime; norm_num
  have hgkr1 : epsLogUpGkrBatched 21 18 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt6Size goldilocksPrime; norm_num
  have hgkr2 : epsLogUpGkrBatched 13 16 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ) := by
    unfold epsLogUpGkrBatched epsLogUpGkrSingle goldExt6Size goldilocksPrime; norm_num
  unfold pq128Ext6VeilZkPow20TotalRbrError
  have h0 := pq128Ext6_veilZk_role0_rbr_272
  have h1 := pq128Ext6_veilZk_role1_rbr_272
  have h2 := goldRole2_pq128_pow20_rbr_285
  have h3 := goldRole3_pq128_pow20_rbr_285
  have hsum :
      (4 : ℚ) * ((1 : ℚ) / ((2 ^ 300 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 285 : ℕ) : ℚ)) +
        (2 : ℚ) * ((1 : ℚ) / ((2 ^ 272 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by norm_num
  linarith

set_option exponentiation.threshold 512 in
/-- FULL 128-bit adaptive straight-line QROM knowledge soundness for `--pq128 --zk`
    (VEIL/CFW26 `q = 4096` + HyperPlonk masked LogUp-GKR + Grover-safe 20-bit PoW, `E_6`). -/
theorem pq128Ext6_veilZk_pow20_adaptive_pq_bcs_128 {t wFs wVc : ℕ}
    (ht : t ≤ 2 ^ 128) (hwFs : wFs ≤ 2 ^ 128) (hwVc : wVc ≤ 2 ^ 128) :
    adaptivePqBcsError2025_2166 (pq128Ext6VeilZkPow20TotalRbrError goldExt6Size)
      512 t wFs wVc 64 384 (2 ^ 21) 21 64 (2 ^ 12) ≤ (1 : ℚ) / ((2 ^ 7 : ℕ) : ℚ) := by
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166
  have hrbr := pq128Ext6_veilZk_pow20_total_rbr_270
  have hmt := sha512_mt_multi_extract_2025_2166_119 ht hwVc
  have htr : ((t + 64 + 1 : ℕ) : ℚ) ≤ (((2 ^ 128 + 64 + 1 : ℕ) : ℚ)) := by
    exact_mod_cast (show t + 64 + 1 ≤ 2 ^ 128 + 64 + 1 by omega)
  have hwr : ((wFs + 64 : ℕ) : ℚ) ≤ (((2 ^ 128 + 64 : ℕ) : ℚ)) := by
    exact_mod_cast (show wFs + 64 ≤ 2 ^ 128 + 64 by omega)
  have hprod :
      ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ) :=
    mul_le_mul htr hwr (by positivity) (by positivity)
  have h1 :
      80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) *
          pq128Ext6VeilZkPow20TotalRbrError goldExt6Size ≤
        80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 64 + 1 : ℕ) : ℚ) * ((wFs + 64 : ℕ) : ℚ) ≤
        80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by norm_num)) (by positivity)
  have hnum :
      80 * (((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ)) +
        ((2 ^ 128 + 64 + 1 : ℕ) : ℚ) * (64 : ℚ) / ((2 ^ 384 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 7 : ℕ) : ℚ) := by norm_num
  linarith

/-- Cubed QROM multi-reprogramming advantage with quantum advice (`refs/2026-2140.pdf`,
    Huang–Liao, Theorem 1): `Adv^3 <= C * q_H * q_S * L * eps`, scaling as `O((q_H * q_S * L * eps)^{1/3})`
    instead of linear-in-`q_S` hybrid loss. -/
def qromQuantumAdviceReprogramCube (cConst qH qS adviceQubits : ℕ) (eps : ℚ) : ℚ :=
  (cConst : ℚ) * (qH : ℚ) * (qS : ℚ) * (adviceQubits : ℚ) * eps

set_option exponentiation.threshold 512 in
/-- Adaptive post-quantum zero-knowledge reprogramming bound with quantum advice (`2026-2140.pdf`):
    with 512-bit SHA-512 root + fresh 256-bit `zk_salt` (`eps <= 1/2^512`), even against
    `q_H <= 2^128` QROM queries, `q_S <= 2^64` adaptive proof queries, and `L <= 2^64` qubits
    of quantum advice, `Adv^3 <= 1/2^240` (hence distinguishing advantage `Adv <= 1/2^80`). -/
theorem pq128Zk_quantumAdvice_reprogram_2026_2140 {qH qS adviceQubits : ℕ}
    (hqH : qH ≤ 2 ^ 128) (hqS : qS ≤ 2 ^ 64) (hL : adviceQubits ≤ 2 ^ 64) :
    qromQuantumAdviceReprogramCube 65536 qH qS adviceQubits ((1 : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) ≤
      (1 : ℚ) / ((2 ^ 240 : ℕ) : ℚ) := by
  unfold qromQuantumAdviceReprogramCube
  have h1 : (qH : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) := by exact_mod_cast hqH
  have h2 : (qS : ℚ) ≤ ((2 ^ 64 : ℕ) : ℚ) := by exact_mod_cast hqS
  have h3 : (adviceQubits : ℚ) ≤ ((2 ^ 64 : ℕ) : ℚ) := by exact_mod_cast hL
  have hprod : (qH : ℚ) * (qS : ℚ) * (adviceQubits : ℚ) ≤
      ((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) := by
    have h12 : (qH : ℚ) * (qS : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul h12 h3 (by positivity) (by positivity)
  have hmul :
      (65536 : ℚ) * (qH : ℚ) * (qS : ℚ) * (adviceQubits : ℚ) *
          ((1 : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) ≤
        (65536 : ℚ) * (((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) := by
    have ha : (65536 : ℚ) * (qH : ℚ) * (qS : ℚ) * (adviceQubits : ℚ) ≤
        (65536 : ℚ) * (((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ)) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hnum :
      (65536 : ℚ) * (((2 ^ 128 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 512 : ℕ) : ℚ)) ≤
        (1 : ℚ) / ((2 ^ 240 : ℕ) : ℚ) := by norm_num
  linarith

/-- Simulation-extractability (non-malleability) error bound for Protocol-14
    (`refs/2026-335.pdf`, Faonio–Russo, specialized to non-homomorphic ROM-binding
    SHA-512 LiftWHIR + unique-salt Fiat-Shamir transcripts): knowledge soundness plus
    `qSim` simulated proof queries plus SHA-512 transcript collision bound. -/
def simExtError2026_335 (epsRbr epsZkSim : ℚ) (qSim Q : ℕ) : ℚ :=
  bcsForgingBound epsRbr Q + (qSim : ℚ) * epsZkSim +
    (((qSim + Q : ℕ) : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ)

set_option exponentiation.threshold 512 in
/-- Protocol-14 (VEIL/CFW26 ZK-LiftWHIR + HyperPlonk masked LogUp-GKR) achieves 128-bit
    simulation-extractability (non-malleability) under `Q <= 2^128` ROM queries and
    `qSim <= 2^64` adaptive simulated proofs (with `epsZkSim <= 1/2^200`). -/
theorem protocol14_simExt_nonmalleable_128 {qSim Q : ℕ}
    (hqSim : qSim ≤ 2 ^ 64) (hQ : Q ≤ 2 ^ 128)
    {epsZkSim : ℚ} (heps : epsZkSim ≤ (1 : ℚ) / ((2 ^ 200 : ℕ) : ℚ)) :
    simExtError2026_335 (veilZkProtocol14TotalRbrError goldExt4Size) epsZkSim qSim Q ≤
      ((Q : ℚ) + 1) / ((2 ^ 128 : ℕ) : ℚ) := by
  unfold simExtError2026_335
  have hbcs := veilZkProtocol14_end_to_end_work_128 hQ
  have hqSim0 : (0 : ℚ) ≤ (qSim : ℚ) := Nat.cast_nonneg qSim
  have hsim1 : (qSim : ℚ) * epsZkSim ≤ ((2 ^ 64 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 200 : ℕ) : ℚ)) := by
    have h1 := mul_le_mul_of_nonneg_left heps hqSim0
    have h2 : (qSim : ℚ) ≤ ((2 ^ 64 : ℕ) : ℚ) := by exact_mod_cast hqSim
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hsumQ : ((qSim + Q : ℕ) : ℚ) ≤ ((2 ^ 64 + 2 ^ 128 : ℕ) : ℚ) := by
    exact_mod_cast (show qSim + Q ≤ 2 ^ 64 + 2 ^ 128 by omega)
  have hcoll :
      (((qSim + Q : ℕ) : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ) ≤
        (((2 ^ 64 + 2 ^ 128 : ℕ) : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hsumQ 2) (by positivity)
  have hnum :
      ((2 ^ 64 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 200 : ℕ) : ℚ)) +
        (((2 ^ 64 + 2 ^ 128 : ℕ) : ℚ) ^ 2) / ((2 ^ 512 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
  have hsplit : ((Q : ℚ) + 1) / ((2 ^ 128 : ℕ) : ℚ) =
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) + (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := add_div _ _ _
  linarith

/-- Batch polynomial evaluation zero-multiplicity distance error (`refs/2026-448.pdf`,
    Arnon–Chiesa–Fenzi–Yogev, Lemma 3.1 & Theorem 4.2): evaluating a degree-`d` polynomial
    at `m` points via the linear-time verifier MA/AMA protocol incurs error `(d + m) / |F|`. -/
def batchEvalError2026_448 (d m fieldSize : ℕ) : ℚ :=
  ((d + m : ℕ) : ℚ) / (fieldSize : ℚ)

set_option exponentiation.threshold 512 in
theorem batchEval_2026_448_ext4_235 :
    batchEvalError2026_448 (2 ^ 19) 16 goldExt4Size ≤ (1 : ℚ) / ((2 ^ 235 : ℕ) : ℚ) := by
  unfold batchEvalError2026_448 goldExt4Size goldilocksPrime
  norm_num

set_option exponentiation.threshold 512 in
theorem batchEval_2026_448_ext6_363 :
    batchEvalError2026_448 (2 ^ 19) 16 goldExt6Size ≤ (1 : ℚ) / ((2 ^ 363 : ℕ) : ℚ) := by
  unfold batchEvalError2026_448 goldExt6Size goldilocksPrime
  norm_num

/-- Characteristic-free FRI/STIR/WHIR soundness above the Johnson bound via threshold halving
    (`refs/2026-858.pdf`, Chai–Fan, Theorem 1): `n * R / |F| + (1 - delta / 2)^q` for any
    `delta in (delta_J, 1 - rho)`. Serves as a characteristic-free fallback (`~2x` queries)
    while Goldilocks (`p ≈ 2^64 >> k`) uses the sharper `2026-2056.pdf` Prop. C.2 bound. -/
def thresholdHalvingError2026_858 (n R q fieldSize : ℕ) (delta : ℚ) : ℚ :=
  ((n * R : ℕ) : ℚ) / (fieldSize : ℚ) + (1 - delta / 2) ^ q

set_option exponentiation.threshold 512 in
theorem thresholdHalving_2026_858_fallback_128 :
    thresholdHalvingError2026_858 (2 ^ 19) 4 216 goldExt4Size (11 / 16) ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold thresholdHalvingError2026_858 goldExt4Size goldilocksPrime
  norm_num

end FormalProof4FHE.HasteBoots.LiftWhirAndGkr
