module
public import FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity

@[expose] public section

/-! Machine-checked 128-bit security for the HasteBoots Protocol 13+ / Protocol 15 upgrades
over `GoldilocksExtension4` with 512-bit `SHAKE256-512` (`pow_bits = 0`, No-PoW):
1. **Single Stacked Joint-Tree Role-0 (`25 * K` witness tables + `16` shared `br_key` tables)
   & Role-2 (`27 * K` witness tables + `13` shared `ks_key` tables) Slot Injectivity**:
   Stacking precommitted decomposition `borrows` alongside `(co, ac, in)` across `K` gates
   into one witness Merkle tree assigns every `(gate, slot)` a unique authenticated tree slot
   disjoint from the shared preprocessed key slots.
2. **Sparse Degree-2 Sumcheck Single-Point Claim Aggregation (`BatchFold` & `PlainBatchFold`)**:
   Eliminates all `O(K^2)` missing `(table, stage)` cross-evaluations across Role-0 (`18` vars)
   and Role-2 (`11` vars) at algebraic RBR cost `(M + 2 * m) / |E| < 2^(-234)`.
3. **No-PoW 512-bit-Digest Blowup Pareto Schedules (`B ∈ {2, 4, 8}`)**:
   - `B = 8` (`t_0 = 82`, `[82, 82, 55, 39] + [82, 68] = 408` cosets — `6.63x` fewer initial
     queries and `5.33x` fewer cosets than 544-query Protocol 12)
   - `B = 4` (`t_0 = 122`, `[122, 122, 68, 45] + [122, 90] = 569` cosets)
   - `B = 2` (`t_0 = 278`, `[278, 278, 102, 62] + [278, 153] = 1151` cosets — `2x` smaller LDE)
4. **Shared-Key `K`-Gate Multi-PBS Batch Security (`1 ≤ K ≤ 1024`, unbounded oracle budget
   `∀ Q : ℕ`)**:
   Proves total RBR + Beyond-Johnson candidate-ledger error `≤ 2^(-129)`, causal shared-SHAKE
   prefix work security, and 128-bit `SecurityExperiment.ExpectedWorkSecurity` for simultaneous
   `K`-gate TFHE PBS evaluation (`GoldPbsBatchCorrect K`) and `K`-witness extraction
   (`GoldPbsBatchExtracts K`) opening the shared evaluation key ONCE per batch. -/

namespace FormalProof4FHE.HasteBoots.Protocol15BatchSecurity

open MeasureTheory ProbabilityTheory
open InputIndexedOracle NativeTranscript
open NativeFields (goldilocksModulus)
open WhirParameters WhirSoundness WhirPbsSoundness WhirRomSecurity LiftWhirAndGkr
open WhirClassicalRounds (Dimensions)
open WhirNoPowQueries (mainNoPowSchedule keyNoPowSchedule noPowQueryInput noPowPositions
  noPowBudget single_trial_noPow observeNoPow successNoPow noPowPositions_eq)
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput GoldPbsCorrect GoldPbsExtracts
  goldPbsExtracts_iff_correct goldPbs_circuit_sound)

noncomputable section

/-! ### 1. Joint-Tree Witness/Borrow Stacking & Shared-Key Registry Injectivity -/

/-- Unified `K`-gate Role-0 witness slot index (`25 = 17 co + 4 ac + 2 in + 2 borrows` per gate),
    matching `snarks/src/packed_pbs/canonical.rs:prove_batch_deferred_gkr_prepared`. -/
def role0JointWitnessSlot {K : ℕ} (g : Fin K) (slot : Fin 25) : Fin (25 * K) :=
  ⟨25 * g.val + slot.val, by omega⟩

theorem role0JointWitnessSlot_injective (K : ℕ) :
    Function.Injective (Function.uncurry (@role0JointWitnessSlot K)) := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h
  simp only [Function.uncurry, role0JointWitnessSlot, Fin.mk.injEq] at h
  have hg : g₁.val = g₂.val := by omega
  have hs : s₁.val = s₂.val := by omega
  exact Prod.ext (Fin.ext hg) (Fin.ext hs)

/-- Exact `remap_role0_batch_idx` from `snarks/src/packed_pbs/canonical.rs` (`d = 8, borrow = 2`):
    maps per-gate single-PBS indices `0..41` into `[0 .. 25*K)` (joint witness tree) or
    `[25*K .. 25*K + 16)` (shared `br_key` tree). -/
def remapRole0BatchIdx (K g idx : ℕ) : ℕ :=
  let baseG := 25 * g
  let keyBase := 25 * K
  if idx < 23 then baseG + idx
  else if idx < 39 then keyBase + (idx - 23)
  else baseG + 23 + (idx - 39)

theorem remapRole0BatchIdx_bounds {K g idx : ℕ} (hg : g < K) (hidx : idx < 41) :
    remapRole0BatchIdx K g idx < 25 * K + 16 ∧
    ((idx < 23 ∨ 39 ≤ idx) → remapRole0BatchIdx K g idx < 25 * K) ∧
    ((23 ≤ idx ∧ idx < 39) → 25 * K ≤ remapRole0BatchIdx K g idx) := by
  unfold remapRole0BatchIdx
  dsimp only
  split_ifs with h1 h2 <;> omega

/-- Unified `K`-gate Role-2 witness slot index (`27 = 14 co + 1 input + 12 borrows` per gate),
    matching `snarks/src/packed_key_switch/canonical/protocol.rs:prove_batch_deferred_gkr_inner`. -/
def role2JointWitnessSlot {K : ℕ} (g : Fin K) (slot : Fin 27) : Fin (27 * K) :=
  ⟨27 * g.val + slot.val, by omega⟩

theorem role2JointWitnessSlot_injective (K : ℕ) :
    Function.Injective (Function.uncurry (@role2JointWitnessSlot K)) := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h
  simp only [Function.uncurry, role2JointWitnessSlot, Fin.mk.injEq] at h
  have hg : g₁.val = g₂.val := by omega
  have hs : s₁.val = s₂.val := by omega
  exact Prod.ext (Fin.ext hg) (Fin.ext hs)

/-! ### 2. Sparse Degree-2 Sumcheck Claim Aggregation (`BatchFold` & `PlainBatchFold`) -/

/-- RBR soundness error of `BatchFoldProof` / `PlainBatchFoldProof` (`pcs/src/matrix_weighted/whir/batchfold.rs`):
    - Degree-`< numSupportTerms` power challenge `rho` over queried `(stage, table, row)` triples
    - `numVars`-round degree-2 sumcheck (`2 / fieldSize` per round) reducing all multi-stage and
      Virtual-NTT matrix claims to a single common multilinear evaluation point `eq(r^*, .)`. -/
def epsBatchFoldSparse (numSupportTerms numVars fieldSize : ℕ) : ℚ :=
  ((numSupportTerms + 2 * numVars : ℕ) : ℚ) / (fieldSize : ℚ)

theorem epsBatchFoldSparse_nonneg (m v f : ℕ) : 0 ≤ epsBatchFoldSparse m v f := by
  unfold epsBatchFoldSparse
  positivity

theorem epsBatchFoldSparse_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (v f : ℕ) :
    epsBatchFoldSparse m₁ v f ≤ epsBatchFoldSparse m₂ v f := by
  unfold epsBatchFoldSparse
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg f)
  exact Nat.cast_le.mpr (by omega)

/-! ### 3. No-PoW 512-bit-Digest Blowup Pareto Schedules (`B = 8, t_0 = 82` & `B = 2, t_0 = 278`) -/

/-- Compact-proof / ultra-fast-verify No-PoW (`pow_bits = 0`) Role-0 LiftWHIR schedule at `B = 8`
    (`logBlowup = 3`, `t_0 = 82`, `258` cosets — `6.63x` fewer initial queries than 544-query v12). -/
def mainNoPowB8Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 3
    foldingFactors := [1, 4, 4, 3]
    domainShifts := [1, 2, 2, 1]
    queries := [82, 82, 55, 39]
    finalVars := 6 }

/-- Compact-proof / ultra-fast-verify No-PoW (`pow_bits = 0`) Role-2 WHIR schedule at `B = 8`
    (`logBlowup = 3`, `t_0 = 82`, `150` cosets). -/
def keyNoPowB8Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 3
    foldingFactors := [2, 3]
    domainShifts := [1, 1]
    queries := [82, 68]
    finalVars := 6 }

/-- Fast-LDE No-PoW (`pow_bits = 0`) Role-0 LiftWHIR schedule at `B = 2`
    (`logBlowup = 1`, `t_0 = 278`, `720` cosets, `2x` smaller RS LDE & Merkle trees). -/
def mainNoPowB2Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 1
    foldingFactors := [1, 4, 4, 3]
    domainShifts := [1, 2, 2, 1]
    queries := [278, 278, 102, 62]
    finalVars := 6 }

/-- Fast-LDE No-PoW (`pow_bits = 0`) Role-2 WHIR schedule at `B = 2`
    (`logBlowup = 1`, `t_0 = 278`, `431` cosets). -/
def keyNoPowB2Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 1
    foldingFactors := [2, 3]
    domainShifts := [1, 1]
    queries := [278, 153]
    finalVars := 6 }

theorem noPow_pareto_schedules_valid :
    mainNoPowB8Schedule.Valid ∧ keyNoPowB8Schedule.Valid ∧
    mainNoPowB2Schedule.Valid ∧ keyNoPowB2Schedule.Valid ∧
    Dimensions mainNoPowB8Schedule ∧ Dimensions keyNoPowB8Schedule ∧
    Dimensions mainNoPowB2Schedule ∧ Dimensions keyNoPowB2Schedule ∧
    mainNoPowB8Schedule.queries.sum = 258 ∧ keyNoPowB8Schedule.queries.sum = 150 ∧
    mainNoPowB2Schedule.queries.sum = 720 ∧ keyNoPowB2Schedule.queries.sum = 431 := by
  refine ⟨by unfold WhirSchedule.Valid mainNoPowB8Schedule; decide,
    by unfold WhirSchedule.Valid keyNoPowB8Schedule; decide,
    by unfold WhirSchedule.Valid mainNoPowB2Schedule; decide,
    by unfold WhirSchedule.Valid keyNoPowB2Schedule; decide,
    by unfold Dimensions mainNoPowB8Schedule; decide +kernel,
    by unfold Dimensions keyNoPowB8Schedule; decide +kernel,
    by unfold Dimensions mainNoPowB2Schedule; decide +kernel,
    by unfold Dimensions keyNoPowB2Schedule; decide +kernel,
    by unfold mainNoPowB8Schedule; decide,
    by unfold keyNoPowB8Schedule; decide,
    by unfold mainNoPowB2Schedule; decide,
    by unfold keyNoPowB2Schedule; decide⟩

/-- Concrete 82-query (`B = 8, log_inv_rate = 3, pow_bits = 0`) single-round Role-0 coset
    agreement bound: `((33 : ℚ) / 100) ^ 82 ≤ 1 / 2^131` with zero PoW grinding. -/
theorem role0_round0_noPow_82_B8_query_bound (tr : Transcript)
    {bits : ℕ} (fits : bits ≤ 64) (allowed : Finset (Fin (2 ^ bits)))
    (hfar : (allowed.card : ℚ) / 2 ^ bits ≤ round7AgreementUpper 3) :
    law {w | ∀ j ∈ noPowPositions tr bits 82 w, j ∈ allowed.image Fin.val} ≤
      ENNReal.ofReal (((1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) : ℚ) : ℝ) := by
  have hsub :
      {w | ∀ j ∈ noPowPositions tr bits 82 w, j ∈ allowed.image Fin.val} ⊆
      {w | successNoPow allowed (observeNoPow (noPowQueryInput tr 82) 82 w)} := by
    intro w hw j
    have hw' : ∀ k ∈ noPowPositions tr bits 82 w, k ∈ allowed.image Fin.val := hw
    rw [noPowPositions_eq] at hw'
    have mem := hw' _ (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp mem
    exact (Fin.ext he : a = _) ▸ ha
  refine (measure_mono hsub).trans ((single_trial_noPow _ 82 fits allowed).trans ?_)
  apply ofReal_rat_le_of_le
  have hpow : noPowBudget 82 bits allowed.card ≤ (round7AgreementUpper 3) ^ 82 := by
    unfold noPowBudget
    exact pow_le_pow_left₀ (by positivity) hfar _
  have hnum : (round7AgreementUpper 3) ^ 82 ≤ (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) := by
    unfold round7AgreementUpper
    norm_num
  exact hpow.trans hnum

/-! ### 4. Shared-Key `K`-Gate Multi-PBS Batch (`Protocol 15`) 129-Bit RBR Calibration -/

/-- Per-gate algebraic PIOP + Blind-Rotation / Key-Switch Multiplicative-GKR RBR error. -/
def perGatePiopAndGkrError : ℚ :=
  pbsAlgebraicPiopError goldExt4Size +
    epsMultGkrBatched 21 18 goldExt4Size +
    epsMultGkrBatched 13 9 goldExt4Size

/-- Complete end-to-end RBR soundness error for a `K`-gate Shared-Key Multi-PBS Batch proof
    (`PROTOCOL_VERSION_GKR_BATCH = 15`) with `BatchFold` + `PlainBatchFold` claim aggregation,
    ONE joint Role-0 witness tree (`180 * K` witness rows + `192` shared `br_key` rows),
    and ONE joint Role-2 witness tree (`27 * K` witness tables + `13` shared `ks_key` tables). -/
def protocol15BatchNoPowRbrError (mainSched keySched : WhirSchedule) (K : ℕ) : ℚ :=
  (K : ℚ) * perGatePiopAndGkrError +
    (epsBatchFoldSparse (612 * K) 18 goldExt4Size +
      step6PowLiftWhirRbrError round7AgreementUpper mainSched 0 (180 * K + 192) 0 1 4 goldExt4Size +
      epsTwoRoundDeepOodZk2026_3053 18 2 0 goldExt4Size) +
    (epsBatchFoldSparse (68 * K) 11 goldExt4Size +
      step6PowMultiRootWhirRbrError round7AgreementUpper keySched 0 (27 * K + 13) 1 4 goldExt4Size)

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

theorem perGatePiopAndGkrError_nonneg : 0 ≤ perGatePiopAndGkrError := by
  simp only [perGatePiopAndGkrError, pbsAlgebraicPiopError, epsMultGkrBatched,
    epsLogUpGkrSingle, goldExt4Size, goldilocksPrime]
  norm_num

theorem protocol15Batch_mono_K (mainSched keySched : WhirSchedule)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    protocol15BatchNoPowRbrError mainSched keySched K₁ ≤
      protocol15BatchNoPowRbrError mainSched keySched K₂ := by
  unfold protocol15BatchNoPowRbrError step6PowLiftWhirRbrError step6PowMultiRootWhirRbrError
  have h1 : (K₁ : ℚ) * perGatePiopAndGkrError ≤ (K₂ : ℚ) * perGatePiopAndGkrError :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) perGatePiopAndGkrError_nonneg
  have h2 : epsBatchFoldSparse (612 * K₁) 18 goldExt4Size ≤
      epsBatchFoldSparse (612 * K₂) 18 goldExt4Size :=
    epsBatchFoldSparse_mono (by omega) _ _
  have h3 : ((180 * K₁ + 192 + 2 : ℕ) : ℚ) / (goldExt4Size : ℚ) ≤
      ((180 * K₂ + 192 + 2 : ℕ) : ℚ) / (goldExt4Size : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have h4 : epsBatchFoldSparse (68 * K₁) 11 goldExt4Size ≤
      epsBatchFoldSparse (68 * K₂) 11 goldExt4Size :=
    epsBatchFoldSparse_mono (by omega) _ _
  have h5 : ((27 * K₁ + 13 + 1 : ℕ) : ℚ) / (goldExt4Size : ℚ) ≤
      ((27 * K₂ + 13 + 1 : ℕ) : ℚ) / (goldExt4Size : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  linarith

/-- At `B = 4, t_0 = 122, pow_bits = 0`, EVERY batch size `K ≤ 1024` (`K = 1, 8, 16, 64, ..., 1024`)
    satisfies `protocol15BatchNoPowRbrError + WhirCandidateLedger.extra ≤ 1 / 2^129`. -/
theorem protocol15Batch_B4_rbr_129 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol15BatchNoPowRbrError mainNoPowSchedule keyNoPowSchedule K ∧
    protocol15BatchNoPowRbrError mainNoPowSchedule keyNoPowSchedule K +
      WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol15BatchNoPowRbrError mainNoPowSchedule keyNoPowSchedule 0 := by
    simp only [protocol15BatchNoPowRbrError, perGatePiopAndGkrError, epsBatchFoldSparse,
      mainNoPowSchedule, keyNoPowSchedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin,
      bjListSize, round7Role0C128Schedule, step6Role2V13C128Schedule, goldExt4Size,
      goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
      WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
      List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol15BatchNoPowRbrError mainNoPowSchedule keyNoPowSchedule 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol15BatchNoPowRbrError, perGatePiopAndGkrError,
      epsBatchFoldSparse, mainNoPowSchedule, keyNoPowSchedule, pbsAlgebraicPiopError,
      epsMultGkrBatched, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053,
      epsBatch, epsBjOod, epsBjShiftLin, bjListSize, round7Role0C128Schedule,
      step6Role2V13C128Schedule, goldExt4Size, goldilocksPrime, WhirSchedule.numRounds,
      WhirSchedule.roundVars, WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil,
      List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol15Batch_mono_K _ _ (Nat.zero_le K)),
    (add_le_add_left (protocol15Batch_mono_K _ _ hK) _).trans hmax⟩

/-- At `B = 8, t_0 = 82, pow_bits = 0` (`408` total cosets across Role-0 + Role-2), EVERY batch
    size `K ≤ 1024` satisfies `protocol15BatchNoPowRbrError + WhirCandidateLedger.extra ≤ 1 / 2^129`. -/
theorem protocol15Batch_B8_rbr_129 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol15BatchNoPowRbrError mainNoPowB8Schedule keyNoPowB8Schedule K ∧
    protocol15BatchNoPowRbrError mainNoPowB8Schedule keyNoPowB8Schedule K +
      WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol15BatchNoPowRbrError mainNoPowB8Schedule keyNoPowB8Schedule 0 := by
    simp only [protocol15BatchNoPowRbrError, perGatePiopAndGkrError, epsBatchFoldSparse,
      mainNoPowB8Schedule, keyNoPowB8Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol15BatchNoPowRbrError mainNoPowB8Schedule keyNoPowB8Schedule 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol15BatchNoPowRbrError, perGatePiopAndGkrError,
      epsBatchFoldSparse, mainNoPowB8Schedule, keyNoPowB8Schedule, pbsAlgebraicPiopError,
      epsMultGkrBatched, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
      goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
      WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
      List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol15Batch_mono_K _ _ (Nat.zero_le K)),
    (add_le_add_left (protocol15Batch_mono_K _ _ hK) _).trans hmax⟩

/-- At `B = 2, t_0 = 278, pow_bits = 0` (`2x` smaller LDE domain), EVERY batch size `K ≤ 1024`
    satisfies `protocol15BatchNoPowRbrError + WhirCandidateLedger.extra ≤ 1 / 2^129`. -/
theorem protocol15Batch_B2_rbr_129 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol15BatchNoPowRbrError mainNoPowB2Schedule keyNoPowB2Schedule K ∧
    protocol15BatchNoPowRbrError mainNoPowB2Schedule keyNoPowB2Schedule K +
      WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol15BatchNoPowRbrError mainNoPowB2Schedule keyNoPowB2Schedule 0 := by
    simp only [protocol15BatchNoPowRbrError, perGatePiopAndGkrError, epsBatchFoldSparse,
      mainNoPowB2Schedule, keyNoPowB2Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol15BatchNoPowRbrError mainNoPowB2Schedule keyNoPowB2Schedule 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol15BatchNoPowRbrError, perGatePiopAndGkrError,
      epsBatchFoldSparse, mainNoPowB2Schedule, keyNoPowB2Schedule, pbsAlgebraicPiopError,
      epsMultGkrBatched, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
      goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
      WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
      List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol15Batch_mono_K _ _ (Nat.zero_le K)),
    (add_le_add_left (protocol15Batch_mono_K _ _ hK) _).trans hmax⟩

/-! ### 5. Shared-Key `K`-Gate Multi-PBS Batch Evaluation & Extraction `ExpectedWorkSecurity … 128` -/

/-- Public `K`-gate TFHE PBS batch statement sharing ONE public bootstrapping/key-switching key. -/
structure GoldPbsBatchInstance (K : ℕ) where
  stride : ℕ
  key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13
  inputs : Fin K → NativePBS.Inputs goldilocksModulus 728

abbrev GoldPbsBatchOutput (K : ℕ) := Fin K → GoldPbsOutput

def GoldPbsBatchInstance.gate {K : ℕ} (inst : GoldPbsBatchInstance K) (g : Fin K) :
    GoldPbsInstance where
  stride := inst.stride
  key := inst.key
  input := inst.inputs g

/-- All `K` TFHE PBS gates evaluate accurately against the shared public key (`CanonicalPBS.evaluate 8 5`). -/
def GoldPbsBatchCorrect (K : ℕ) (inst : GoldPbsBatchInstance K) (outs : GoldPbsBatchOutput K) : Prop :=
  ∀ g : Fin K, GoldPbsCorrect (inst.gate g) (outs g)

/-- All `K` TFHE PBS gates simultaneously extract valid execution traces (`CanonicalPBS.extract 8 5`). -/
def GoldPbsBatchExtracts (K : ℕ) (inst : GoldPbsBatchInstance K) (outs : GoldPbsBatchOutput K) : Prop :=
  ∀ g : Fin K, GoldPbsExtracts (inst.gate g) (outs g)

theorem goldPbsBatchExtracts_eq_correct (K : ℕ) :
    GoldPbsBatchExtracts K = GoldPbsBatchCorrect K := by
  funext inst outs
  apply propext
  exact ⟨fun h g => (goldPbsExtracts_iff_correct _ _).mp (h g),
    fun h g => (goldPbsExtracts_iff_correct _ _).mpr (h g)⟩

theorem goldPbsBatch_circuit_sound {K r m k : ℕ}
    {circuits : Fin K → WhirGateLayout.Circuit r m k}
    {aWit gWit : Fin K → WhirOtp.Memory}
    {inst : GoldPbsBatchInstance K} {outs : GoldPbsBatchOutput K}
    (valid : ∀ g : Fin K, WhirRadixRows.Valid (circuits g) (aWit g) (gWit g))
    (reg : ∀ g : Fin K, WhirPbsRelation.Registered (circuits g) ((inst.gate g).toClaim (outs g))) :
    GoldPbsBatchCorrect K inst outs ∧ GoldPbsBatchExtracts K inst outs :=
  ⟨fun g => (goldPbs_circuit_sound (valid g) (reg g)).1,
   fun g => (goldPbs_circuit_sound (valid g) (reg g)).2⟩

/-- Unbounded-budget causal shared-SHAKE256 prefix work security for any calibrated `ε ≤ 2^(-129)`
    (`B ∈ {2, 4, 8}`, `BatchFold` + `Joint-Tree`, and `1 ≤ K ≤ 1024`). -/
theorem calibrated_rbr_prefix_work_128
    {S Tape : Type} [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape]
    (eps : ℚ) (_heps0 : 0 ≤ eps) (heps : eps ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ))
    (step : S → OracleMachine.Command S Bool) (good : S → Prop) (init : Tape → S)
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    (Q : ℕ)
    (initial : ∀ t, ¬ good (init t))
    (noImmediate : ∀ t, step (init t) ≠ .done true)
    (checks : WhirMachinePrefixes.Checks step good init Q eps) :
    (2 : ENNReal) ^ 128 * (coins.prod law) (WhirMachinePrefixes.accepted step init Q) ≤
      (Q : ENNReal) := by
  by_cases hQ : Q ≤ 2 ^ 128
  · exact WhirMachinePrefixes.work step good init coins hQ le_rfl initial noImmediate
      (WhirMachinePrefixes.checked_rate step good init (by positivity) heps checks)
  · have hgt : (2 ^ 128 : ℕ) ≤ Q := Nat.le_of_lt (Nat.lt_of_not_ge hQ)
    have hprob : (coins.prod law) (WhirMachinePrefixes.accepted step init Q) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (by simp)
    calc
      (2 : ENNReal) ^ 128 * (coins.prod law) (WhirMachinePrefixes.accepted step init Q)
          ≤ (2 : ENNReal) ^ 128 * 1 := mul_le_mul_of_nonneg_left hprob bot_le
      _ = ((2 ^ 128 : ℕ) : ENNReal) := by rw [mul_one]; norm_cast
      _ ≤ (Q : ENNReal) := Nat.cast_le.mpr hgt

/-- Selectable No-PoW 512-bit-SHAKE256 Blowup Pareto profile (`B = 2, 4, 8`). -/
inductive NoPowBlowupProfile where
  | b2_t278
  | b4_t122
  | b8_t82
  deriving DecidableEq, Repr

def NoPowBlowupProfile.schedules : NoPowBlowupProfile → WhirSchedule × WhirSchedule
  | .b2_t278 => (mainNoPowB2Schedule, keyNoPowB2Schedule)
  | .b4_t122 => (mainNoPowSchedule, keyNoPowSchedule)
  | .b8_t82 => (mainNoPowB8Schedule, keyNoPowB8Schedule)

def NoPowBlowupProfile.batchRbrError (prof : NoPowBlowupProfile) (K : ℕ) : ℚ :=
  protocol15BatchNoPowRbrError prof.schedules.1 prof.schedules.2 K

theorem NoPowBlowupProfile.batchRbrError_129 (prof : NoPowBlowupProfile) {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ prof.batchRbrError K ∧
    prof.batchRbrError K ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have hExtra : (0 : ℚ) ≤ WhirCandidateLedger.extra := by
    unfold WhirCandidateLedger.extra; positivity
  cases prof with
  | b2_t278 =>
      dsimp only [NoPowBlowupProfile.batchRbrError, NoPowBlowupProfile.schedules]
      obtain ⟨h0, hle⟩ := protocol15Batch_B2_rbr_129 hK
      exact ⟨h0, by linarith⟩
  | b4_t122 =>
      dsimp only [NoPowBlowupProfile.batchRbrError, NoPowBlowupProfile.schedules]
      obtain ⟨h0, hle⟩ := protocol15Batch_B4_rbr_129 hK
      exact ⟨h0, by linarith⟩
  | b8_t82 =>
      dsimp only [NoPowBlowupProfile.batchRbrError, NoPowBlowupProfile.schedules]
      obtain ⟨h0, hle⟩ := protocol15Batch_B8_rbr_129 hK
      exact ⟨h0, by linarith⟩

/-- Permissionless adaptive attacker against `K`-gate Shared-Key Multi-PBS (`Protocol 15`)
    under any No-PoW 512-bit-SHAKE256 Pareto profile `prof ∈ {B=2, B=4, B=8}` and unbounded
    randomized step budget `budget : Tape → ℕ`. -/
structure BatchNoPowPbsAdversary (prof : NoPowBlowupProfile) (K : ℕ)
    (Tape S : Type) [MeasurableSpace Tape] where
  coins : Measure Tape
  coinsProb : IsProbabilityMeasure coins
  budget : Tape → ℕ
  batchOf : Tape → GoldPbsBatchInstance K
  claimedOf : Tape → GoldPbsBatchOutput K
  r : ℕ
  m : ℕ
  k : ℕ
  circuitsOf : Tape → Fin K → WhirGateLayout.Circuit r m k
  registered : ∀ t (g : Fin K),
    WhirPbsRelation.Registered (circuitsOf t g) (((batchOf t).gate g).toClaim (claimedOf t g))
  step : S → OracleMachine.Command S Bool
  init : Tape → S
  good : S → Prop
  initialWitness : ∀ t, good (init t) →
    ∃ aWit gWit : Fin K → WhirOtp.Memory,
      ∀ g : Fin K, WhirRadixRows.Valid (circuitsOf t g) (aWit g) (gWit g)
  noImmediate : ∀ t, step (init t) ≠ .done true
  stepChecks : ∀ t, ¬ GoldPbsBatchCorrect K (batchOf t) (claimedOf t) →
    WhirMachinePrefixes.Checks step good (fun _ : Unit => init t)
      (budget t) (prof.batchRbrError K)

attribute [instance] BatchNoPowPbsAdversary.coinsProb

local instance {K : ℕ} :
    MeasurableSpace (Option (SecurityExperiment.Event (GoldPbsBatchInstance K) (GoldPbsBatchOutput K))) := ⊤
local instance {K : ℕ} :
    MeasurableSpace (SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)) :=
  MeasurableSpace.pi

open scoped Classical

/-- Chronological `SecurityExperiment.History` emitted by a `K`-gate `BatchNoPowPbsAdversary`. -/
def batchNoPowHistory {prof : NoPowBlowupProfile} {K : ℕ} {Tape S : Type} [MeasurableSpace Tape]
    (adv : BatchNoPowPbsAdversary prof K Tape S) (tw : Tape × World) :
    SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)
  | 0 =>
      let prim : SecurityExperiment.PrimitiveWork := ⟨0, 0, 0⟩
      some (.work .attacker ⟨prim, 0, 0, adv.budget tw.1⟩)
  | 1 =>
      let acc := decide
        ((WhirMachinePrefixes.past adv.step (adv.init tw.1) (adv.budget tw.1) tw.2).run.1 =
          .inr true)
      some (.submission (adv.batchOf tw.1) (adv.claimedOf tw.1) acc)
  | _ + 2 => none

theorem batchNoPowAccepted_measurable {prof : NoPowBlowupProfile} {K : ℕ}
    {Tape S : Type} [MeasurableSpace Tape]
    (adv : BatchNoPowPbsAdversary prof K Tape S) (t : Tape) :
    MeasurableSet {w : World |
      (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
  let prog := WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t)
  have hrep : ObservationReplay.Replayable prog := OracleProgram.run_replay _
  let _inst : Countable (OracleHistoryCharge.Histories prog) :=
    OracleHistoryCharge.histories_countable hrep
  have heq :
      {w : World | (prog w).run.1 = .inr true} =
      ⋃ h : {h : OracleHistoryCharge.Histories prog // h.1.1 = .inr true},
        OracleHistoryCharge.fiber prog h.1 := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨⟨⟨(prog w).run, w, rfl⟩, hw⟩, rfl⟩
    · intro hw
      obtain ⟨⟨⟨log, _, _⟩, htrue⟩, hmem⟩ := Set.mem_iUnion.mp hw
      have hsame : (prog w).run = log := hmem
      change (prog w).run.1 = .inr true
      rw [hsame]
      exact htrue
  rw [heq]
  exact MeasurableSet.iUnion fun h => OracleHistoryCharge.fiber_measurable hrep h.1

theorem batchNoPowHistory_measurable {prof : NoPowBlowupProfile} {K : ℕ} {Tape S : Type}
    [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape]
    (adv : BatchNoPowPbsAdversary prof K Tape S) :
    Measurable (batchNoPowHistory adv) := by
  refine Measurable.of_eval fun n => ?_
  rcases n with _ | _ | n
  · have h0 : Measurable (fun t : Tape =>
        (some (.work .attacker ⟨⟨0, 0, 0⟩, 0, 0, adv.budget t⟩) :
          Option (SecurityExperiment.Event (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)))) :=
      Measurable.of_discrete
    exact h0.comp measurable_fst
  · intro U _
    have hsplit :
        (fun tw : Tape × World => batchNoPowHistory adv tw 1) ⁻¹' U =
        ⋃ t : Tape,
          ({t} ×ˢ (if (some (.submission (adv.batchOf t) (adv.claimedOf t) true) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}
            else ∅)) ∪
          ({t} ×ˢ (if (some (.submission (adv.batchOf t) (adv.claimedOf t) false) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}ᶜ
            else ∅)) := by
      ext ⟨t, w⟩
      simp only [batchNoPowHistory, Set.mem_preimage, Set.mem_iUnion, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff]
      by_cases hacc :
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true
      · simp only [hacc, decide_true]
        constructor
        · intro hU
          refine ⟨t, Or.inl ⟨rfl, ?_⟩⟩
          simp [hU, hacc]
        · rintro ⟨i, ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩⟩
          · split_ifs at hmem with hU
            · exact hU
            · cases hmem
          · split_ifs at hmem
            · exact (hmem hacc).elim
            · cases hmem
      · simp only [hacc, decide_false]
        constructor
        · intro hU
          refine ⟨t, Or.inr ⟨rfl, ?_⟩⟩
          simp [hU, hacc]
        · rintro ⟨i, ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩⟩
          · split_ifs at hmem
            · exact (hacc hmem).elim
            · cases hmem
          · split_ifs at hmem with hU
            · exact hU
            · cases hmem
    rw [hsplit]
    refine MeasurableSet.iUnion fun t => MeasurableSet.union ?_ ?_
    · refine (measurableSet_singleton t).prod ?_
      split_ifs
      · exact batchNoPowAccepted_measurable adv t
      · exact MeasurableSet.empty
    · refine (measurableSet_singleton t).prod ?_
      split_ifs
      · exact (batchNoPowAccepted_measurable adv t).compl
      · exact MeasurableSet.empty
  · exact measurable_const

def batchNoPowExperiment {prof : NoPowBlowupProfile} {K : ℕ} {Tape S : Type} [MeasurableSpace Tape]
    (adv : BatchNoPowPbsAdversary prof K Tape S) :
    Measure (SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)) :=
  (adv.coins.prod law).map (batchNoPowHistory adv)

theorem batchNoPowHistory_totalSteps {prof : NoPowBlowupProfile} {K : ℕ}
    {Tape S : Type} [MeasurableSpace Tape]
    (adv : BatchNoPowPbsAdversary prof K Tape S) (tw : Tape × World) :
    SecurityExperiment.totalSteps .attacker (batchNoPowHistory adv tw) = (adv.budget tw.1 : ENNReal) := by
  apply le_antisymm
  · apply iSup_le
    intro depth
    rcases depth with _ | _ | depth
    · simp [SecurityExperiment.prefixSteps]
    · simp [SecurityExperiment.prefixSteps, batchNoPowHistory, SecurityExperiment.eventSteps]
    · have hsum :
          SecurityExperiment.prefixSteps .attacker (batchNoPowHistory adv tw) (depth + 2) =
            adv.budget tw.1 := by
        unfold SecurityExperiment.prefixSteps
        rw [Finset.sum_range_succ']
        rw [Finset.sum_range_succ']
        have hzero :
            ∑ k ∈ Finset.range depth,
              (batchNoPowHistory adv tw (k + 1 + 1)).elim 0 (SecurityExperiment.eventSteps .attacker) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rfl
        rw [hzero]
        simp [batchNoPowHistory, SecurityExperiment.eventSteps]
      rw [hsum]
  · refine le_trans ?_ (le_iSup (fun d =>
      (SecurityExperiment.prefixSteps .attacker (batchNoPowHistory adv tw) d : ENNReal)) 1)
    simp [SecurityExperiment.prefixSteps, batchNoPowHistory, SecurityExperiment.eventSteps]

/-- Full 128-bit `SecurityExperiment.ExpectedWorkSecurity` theorem for `K`-gate Shared-Key
    Multi-PBS (`Protocol 15`, `K ≤ 1024`, `BatchFold` + `Joint-Tree`, `pow_bits = 0`, 512-bit
    `SHAKE256-512`) across all three No-PoW Blowup Pareto profiles (`B = 2, 4, 8`) and unbounded
    randomized attacker step budgets. -/
theorem protocol15Batch_expectedWorkSecurity_128
    (prof : NoPowBlowupProfile) {K : ℕ} (hK : K ≤ 1024)
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (BatchNoPowPbsAdversary prof K Tape S) batchNoPowExperiment (GoldPbsBatchCorrect K) 128 := by
  intro adv
  obtain ⟨heps0, heps129⟩ := prof.batchRbrError_129 hK
  have hmeas := batchNoPowHistory_measurable adv
  unfold SecurityExperiment.falseAcceptance SecurityExperiment.expectedAttackerWork batchNoPowExperiment
  rw [Measure.map_apply hmeas (UnboundedHistorySecurity.historyBad_measurable (GoldPbsBatchCorrect K)),
    lintegral_map (by
      change Measurable
        (fun h : SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K) =>
          ⨆ depth, (SecurityExperiment.prefixSteps .attacker h depth : ENNReal))
      exact Measurable.iSup (UnboundedHistorySecurity.prefixWork_measurable .attacker)) hmeas]
  simp_rw [batchNoPowHistory_totalSteps]
  let badSet : Set (Tape × World) :=
    batchNoPowHistory adv ⁻¹' {h | SecurityExperiment.HistoryBad (GoldPbsBatchCorrect K) h}
  have hbadMeas : MeasurableSet badSet :=
    (UnboundedHistorySecurity.historyBad_measurable (GoldPbsBatchCorrect K)).preimage hmeas
  rw [show (adv.coins.prod law) badSet =
      ∫⁻ t, law (Prod.mk t ⁻¹' badSet) ∂adv.coins from
    Measure.prod_apply hbadMeas]
  rw [← lintegral_const_mul ((2 : ENNReal) ^ 128)
    (measurable_measure_prodMk_left hbadMeas)]
  have hBudgetMeas : Measurable (fun t : Tape => (adv.budget t : ENNReal)) :=
    Measurable.of_discrete
  rw [show (∫⁻ tw : Tape × World, (adv.budget tw.1 : ENNReal) ∂(adv.coins.prod law)) =
      ∫⁻ t : Tape, (adv.budget t : ENNReal) ∂adv.coins from by
    have hf : AEMeasurable (fun tw : Tape × World => (adv.budget tw.1 : ENNReal))
        (adv.coins.prod law) := (hBudgetMeas.comp measurable_fst).aemeasurable
    rw [MeasureTheory.lintegral_prod _ hf]
    simp]
  apply lintegral_mono
  intro t
  dsimp only
  by_cases hcorr : GoldPbsBatchCorrect K (adv.batchOf t) (adv.claimedOf t)
  · have hempty : Prod.mk t ⁻¹' badSet = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨time, inst, outs, hsub, hfalse⟩ := hw
      rcases time with _ | _ | time
      · simp [batchNoPowHistory] at hsub
      · simp only [batchNoPowHistory, Option.some.injEq, SecurityExperiment.Event.submission.injEq] at hsub
        rcases hsub with ⟨rfl, rfl, _⟩
        exact hfalse hcorr
      · simp [batchNoPowHistory] at hsub
    rw [hempty, measure_empty, mul_zero]
    exact bot_le
  · have hinitNotGood : ¬ adv.good (adv.init t) := by
      intro hgood
      obtain ⟨aWit, gWit, hval⟩ := adv.initialWitness t hgood
      exact hcorr (goldPbsBatch_circuit_sound hval (adv.registered t)).1
    have hsub :
        Prod.mk t ⁻¹' badSet ⊆
        {w : World |
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
      intro w hw
      obtain ⟨time, inst, outs, hsub, _⟩ := hw
      rcases time with _ | _ | time
      · simp [batchNoPowHistory] at hsub
      · simp only [batchNoPowHistory, Option.some.injEq, SecurityExperiment.Event.submission.injEq,
          decide_eq_true_eq] at hsub
        exact hsub.2.2
      · simp [batchNoPowHistory] at hsub
    have hunit := calibrated_rbr_prefix_work_128
      (prof.batchRbrError K) heps0 heps129
      adv.step adv.good (fun _ : Unit => adv.init t) (Measure.dirac ())
      (adv.budget t)
      (fun _ => hinitNotGood)
      (fun _ => adv.noImmediate t)
      (adv.stepChecks t hcorr)
    have hdirac :
        ((Measure.dirac ()).prod law)
          (WhirMachinePrefixes.accepted adv.step (fun _ : Unit => adv.init t) (adv.budget t)) =
        law {w : World |
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
      have hset :
          WhirMachinePrefixes.accepted adv.step (fun _ : Unit => adv.init t) (adv.budget t) =
          (Set.univ : Set Unit) ×ˢ
            {w : World |
              (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 =
                .inr true} := by
        ext ⟨_, w⟩
        simp [WhirMachinePrefixes.accepted]
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
    rw [hdirac] at hunit
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans hunit

/-- Simultaneous `K`-witness knowledge-extraction `ExpectedWorkSecurity … 128` theorem for
    Shared-Key Multi-PBS (`Protocol 15`, `K ≤ 1024`, `B ∈ {2, 4, 8}`, `pow_bits = 0`). -/
theorem protocol15Batch_expectedWorkSecurity_knowledge_128
    (prof : NoPowBlowupProfile) {K : ℕ} (hK : K ≤ 1024)
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (BatchNoPowPbsAdversary prof K Tape S) batchNoPowExperiment (GoldPbsBatchExtracts K) 128 := by
  rw [goldPbsBatchExtracts_eq_correct K]
  exact protocol15Batch_expectedWorkSecurity_128 prof hK Tape S

end

end FormalProof4FHE.HasteBoots.Protocol15BatchSecurity
