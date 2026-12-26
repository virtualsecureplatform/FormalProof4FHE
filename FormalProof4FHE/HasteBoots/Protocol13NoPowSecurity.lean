module
public import FormalProof4FHE.HasteBoots.WhirNoPowQueries
public import FormalProof4FHE.HasteBoots.WhirCandidateLedger
public import FormalProof4FHE.HasteBoots.WhirPbsRelation
public import FormalProof4FHE.HasteBoots.CanonicalPBS
public import FormalProof4FHE.HasteBoots.SecurityExperiment
public import FormalProof4FHE.HasteBoots.UnboundedHistorySecurity

@[expose] public section

/-! Standalone permissionless 128-bit security for HasteBoots Protocol 13 (`v13 --no-pow`):
Multi-Root LiftWHIR + Virtual-NTT + Batched Plaintext-RHS Multiplicative-GKR over
`GoldilocksExtension4` (`N = 1024, n = 728, brBits = 8, ksBits = 5`), with `pow_bits = 0`
(`mainNoPowSchedule = [122, 122, 68, 45]`, `keyNoPowSchedule = [122, 90]`).

Key properties established here:
1. Exact Round-by-Round (RBR) + Beyond-Johnson candidate-pair ledger error at `pow_bits = 0`
   is at most `2^(-129)`, reducing initial query count by `4.46x` (`544 -> 122`) while
   eliminating all PoW grinding and seed-timing machinery.
2. Unbounded-budget (`∀ Q : ℕ`, removing `Q ≤ 2^128`) 128-bit causal shared-SHAKE256/SHA-512
   prefix and candidate-ledger work security `(2 : ENNReal)^128 * Pr[accept] ≤ Q`.
3. Permissionless TFHE PBS evaluation soundness (`CanonicalPBS.evaluate 8 5`) and witness
   knowledge extraction (`CanonicalPBS.extract 8 5` / `CanonicalPBS.Relation 8 5`) satisfying
   `SecurityExperiment.ExpectedWorkSecurity … 128` over randomized unbounded-horizon attackers
   without trusted local PBS preparation. -/

namespace FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity

open MeasureTheory ProbabilityTheory
open InputIndexedOracle NativeTranscript
open NativeFields (goldilocksModulus)
open WhirParameters WhirSoundness WhirPbsSoundness WhirRomSecurity LiftWhirAndGkr
open WhirNoPowQueries (mainNoPowSchedule keyNoPowSchedule main13NoPow key13NoPow
  noPow_schedules_valid noPowQueryInput noPowPositions noPowBudget single_trial_noPow
  observeNoPow successNoPow noPowPositions_eq)

noncomputable section

/-! ### 1. Standalone Protocol-13 No-PoW (`t_0 = 122, pow_bits = 0`) RBR & Ledger Calibration -/

/-- Complete end-to-end RBR soundness error for standalone Protocol 13 (`v13 --no-pow`)
    over `GoldilocksExtension4` at `pow_bits = 0`:
    - PBS algebraic PIOP (`pbsAlgebraicPiopError`: Virtual-NTT Hadamard, Accumulator,
      Virtual-NTT Monomial, Linear Reconstruction, Key-Switch)
    - Blind-Rotation 18-table Batched Multiplicative-GKR (`2^21` cells)
    - Key-Switch 9-table Batched Multiplicative-GKR (`2^13` cells)
    - Role-0 186-row Multi-Root LiftWHIR (`[122, 122, 68, 45]`, `pow_bits = 0`) +
      Two-Round DEEP-OOD + 6-stage Deferred Fold
    - Role-2 19-table Multi-Root WHIR (`[122, 90]`, `pow_bits = 0`) + 6-stage Deferred Fold. -/
def protocol13NoPowTotalRbrError : ℚ :=
  pbsAlgebraicPiopError goldExt4Size +
    epsMultGkrBatched 21 18 goldExt4Size +
    epsMultGkrBatched 13 9 goldExt4Size +
    (step6PowLiftWhirRbrError round7AgreementUpper mainNoPowSchedule 0 186 0 16 4 goldExt4Size +
      epsTwoRoundDeepOodZk2026_3053 18 2 0 goldExt4Size +
      epsDeferredStageFold 6 goldExt4Size) +
    (step6PowMultiRootWhirRbrError round7AgreementUpper keyNoPowSchedule 0 19 16 4 goldExt4Size +
      epsDeferredStageFold 6 goldExt4Size)

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

theorem protocol13NoPow_rbr_129 :
    0 ≤ protocol13NoPowTotalRbrError ∧
    protocol13NoPowTotalRbrError ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [protocol13NoPowTotalRbrError, mainNoPowSchedule, keyNoPowSchedule,
    pbsAlgebraicPiopError, epsMultGkrBatched, epsLogUpGkrSingle,
    step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError, step5PowWhirRbrError,
    round7AgreementUpper, errBeyondJohnson, bjAgreementUpper, epsBjLiftDeepZk,
    epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
    epsDeferredStageFold, round7Role0C128Schedule, step6Role2V13C128Schedule,
    goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
    WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem protocol13NoPow_candidate_ledger_129 :
    protocol13NoPowTotalRbrError + WhirCandidateLedger.extra ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [WhirCandidateLedger.extra, protocol13NoPowTotalRbrError,
    mainNoPowSchedule, keyNoPowSchedule, pbsAlgebraicPiopError, epsMultGkrBatched,
    epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
    step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
    epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, epsDeferredStageFold, round7Role0C128Schedule, step6Role2V13C128Schedule,
    goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
    WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

theorem protocol13NoPow_bcs_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound protocol13NoPowTotalRbrError Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 protocol13NoPow_rbr_129.2 hQ

/-- Every Beyond-Johnson proximity list across all 4 Role-0 rounds and 2 Role-2 rounds
    of standalone No-PoW Protocol 13 fits inside the `2^36`-slot candidate ledger. -/
theorem protocol13NoPow_all_listed :
    (∀ i, WhirCandidateLedger.Listed mainNoPowSchedule 0 i) ∧
    (∀ i, WhirCandidateLedger.Listed keyNoPowSchedule 0 i) := by
  obtain ⟨l, _, p, _, _⟩ := WhirCounting.limits
  obtain ⟨a, b, _, _⟩ := WhirCandidateLedger.domains
  refine ⟨fun i => WhirCandidateLedger.listed mainNoPowSchedule 0 i
      (main13NoPow i) (l ⟨i.val, i.isLt⟩) (a ⟨i.val, i.isLt⟩),
    fun i => WhirCandidateLedger.listed keyNoPowSchedule 0 i
      (key13NoPow i) (p ⟨i.val, i.isLt⟩) (b ⟨i.val, i.isLt⟩)⟩

/-! ### 2. Unbounded-Budget Causal Shared-SHAKE Prefix & Candidate-Ledger Work Security -/

/-- Helper lifting any `Q ≤ 2^128` work inequality `(2 : ENNReal)^128 * μ E ≤ Q` on a
    probability space `μ` to ALL `Q : ℕ` without any query cap (for `Q > 2^128`,
    `μ E ≤ μ Set.univ = 1` gives `2^128 * μ E ≤ 2^128 ≤ Q` unconditionally). -/
theorem work_128_unbounded_of_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω)
    (bounded : ∀ Q : ℕ, Q ≤ 2 ^ 128 → (2 : ENNReal) ^ 128 * μ (E Q) ≤ (Q : ENNReal))
    (Q : ℕ) :
    (2 : ENNReal) ^ 128 * μ (E Q) ≤ (Q : ENNReal) := by
  by_cases hQ : Q ≤ 2 ^ 128
  · exact bounded Q hQ
  · have hgt : (2 ^ 128 : ℕ) ≤ Q := Nat.le_of_lt (Nat.lt_of_not_ge hQ)
    have hprob : μ (E Q) ≤ 1 := (measure_mono (Set.subset_univ _)).trans (by simp)
    calc
      (2 : ENNReal) ^ 128 * μ (E Q)
          ≤ (2 : ENNReal) ^ 128 * 1 := mul_le_mul_of_nonneg_left hprob bot_le
      _ = ((2 ^ 128 : ℕ) : ENNReal) := by rw [mul_one]; norm_cast
      _ ≤ (Q : ENNReal) := Nat.cast_le.mpr hgt

/-- Causal shared-SHAKE256/SHA-512 prefix work-security theorem for standalone No-PoW `v13`
    (`t_0 = 122, pow_bits = 0`), valid for ALL `Q : ℕ` (no `Q ≤ 2^128` hypothesis). -/
theorem protocol13NoPow_prefix_work_128
    {S Tape : Type} [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape]
    (step : S → OracleMachine.Command S Bool) (good : S → Prop) (init : Tape → S)
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    (Q : ℕ)
    (initial : ∀ t, ¬ good (init t))
    (noImmediate : ∀ t, step (init t) ≠ .done true)
    (checks : WhirMachinePrefixes.Checks step good init Q protocol13NoPowTotalRbrError) :
    (2 : ENNReal) ^ 128 * (coins.prod law) (WhirMachinePrefixes.accepted step init Q) ≤
      (Q : ENNReal) := by
  by_cases hQ : Q ≤ 2 ^ 128
  · exact WhirMachinePrefixes.work step good init coins hQ le_rfl initial noImmediate
      (WhirMachinePrefixes.checked_rate step good init
        (by positivity) protocol13NoPow_rbr_129.2 checks)
  · have hgt : (2 ^ 128 : ℕ) ≤ Q := Nat.le_of_lt (Nat.lt_of_not_ge hQ)
    have hprob : (coins.prod law) (WhirMachinePrefixes.accepted step init Q) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (by simp)
    calc
      (2 : ENNReal) ^ 128 * (coins.prod law) (WhirMachinePrefixes.accepted step init Q)
          ≤ (2 : ENNReal) ^ 128 * 1 := mul_le_mul_of_nonneg_left hprob bot_le
      _ = ((2 ^ 128 : ℕ) : ENNReal) := by rw [mul_one]; norm_cast
      _ ≤ (Q : ENNReal) := Nat.cast_le.mpr hgt

def checks13NoPow : ℕ :=
  mainNoPowSchedule.foldingFactors.sum + keyNoPowSchedule.foldingFactors.sum

theorem checks13NoPow_eq : checks13NoPow = 17 := by decide +kernel

/-- Candidate-ledger shared-SHAKE256 work-security theorem for standalone No-PoW `v13`
    (`checks13NoPow = 17` sumcheck/fold checkpoints), valid for ALL `fuel : ℕ`. -/
theorem protocol13NoPow_candidate_checked_work_128
    {S : Type} (machine : S → OracleMachine.Command S Bool) (init : S) (good : S → Prop)
    (checks : Fin checks13NoPow → WhirCandidateLedger.Checkpoint S Bool)
    (fuel : ℕ)
    (initial : ¬ good init) (noImmediate : machine init ≠ .done true)
    (conditions : WhirCandidateLedger.Local machine init good checks fuel
      protocol13NoPowTotalRbrError) :
    (2 : ENNReal) ^ 128 * law (WhirCandidateLedger.accepts machine init fuel) ≤
      (fuel : ENNReal) := by
  by_cases hfuel : fuel ≤ 2 ^ 128
  · exact WhirCandidateLedger.checked_work machine init good checks
      (by rw [checks13NoPow_eq]; decide) hfuel protocol13NoPow_candidate_ledger_129
      initial noImmediate conditions
  · have hgt : (2 ^ 128 : ℕ) ≤ fuel := Nat.le_of_lt (Nat.lt_of_not_ge hfuel)
    have hprob : law (WhirCandidateLedger.accepts machine init fuel) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (by simp)
    calc
      (2 : ENNReal) ^ 128 * law (WhirCandidateLedger.accepts machine init fuel)
          ≤ (2 : ENNReal) ^ 128 * 1 := mul_le_mul_of_nonneg_left hprob bot_le
      _ = ((2 ^ 128 : ℕ) : ENNReal) := by rw [mul_one]; norm_cast
      _ ≤ (fuel : ENNReal) := Nat.cast_le.mpr hgt

/-! ### 3. Permissionless TFHE PBS Correctness, Extraction & `ExpectedWorkSecurity … 128` -/

/-- Public Goldilocks TFHE PBS statement (`N = 1024, n = 728, brLevels = 8, ksLevels = 13`). -/
structure GoldPbsInstance where
  stride : ℕ
  key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13
  input : NativePBS.Inputs goldilocksModulus 728

abbrev GoldPbsOutput := NativePublic.Ciphertext goldilocksModulus 728

def GoldPbsInstance.toClaim (inst : GoldPbsInstance) (out : GoldPbsOutput) :
    WhirPbsRelation.Claim where
  n := 1024
  nz := ⟨by decide⟩
  d := 728
  shape := by decide
  brLevels := 8
  ksLevels := 13
  brBits := 8
  ksBits := 5
  stride := inst.stride
  key := inst.key
  input := inst.input
  output := out

/-- Target PBS functional correctness relation (`CanonicalPBS.evaluate 8 5`). -/
def GoldPbsCorrect (inst : GoldPbsInstance) (out : GoldPbsOutput) : Prop :=
  out = CanonicalPBS.evaluate 8 5 inst.stride (by decide) inst.key inst.input

/-- Target PBS knowledge-extraction relation (`CanonicalPBS.extract 8 5` & `CanonicalPBS.Relation 8 5`). -/
def GoldPbsExtracts (inst : GoldPbsInstance) (out : GoldPbsOutput) : Prop :=
  ∃ trace,
    CanonicalPBS.extract 8 5 inst.stride (by decide) inst.key inst.input out = some trace ∧
    CanonicalPBS.Relation 8 5 inst.stride (by decide) inst.key inst.input out trace

theorem goldPbsExtracts_iff_correct (inst : GoldPbsInstance) (out : GoldPbsOutput) :
    GoldPbsExtracts inst out ↔ GoldPbsCorrect inst out := by
  unfold GoldPbsExtracts GoldPbsCorrect
  exact (CanonicalPBS.extraction_succeeds_iff 8 5 inst.stride (by decide) inst.key inst.input out).trans
    eq_comm

theorem goldPbsExtracts_eq_correct : GoldPbsExtracts = GoldPbsCorrect := by
  funext inst out
  exact propext (goldPbsExtracts_iff_correct inst out)

/-- Permissionless algebraic PBS soundness: syntactic circuit registration depends ONLY on
    the public PBS key and public ciphertexts (zero trusted local PBS evaluation); any valid
    extracted circuit witness `(a, g)` forces `GoldPbsCorrect` and `GoldPbsExtracts`. -/
theorem goldPbs_circuit_sound {r m k : ℕ}
    {c : WhirGateLayout.Circuit r m k} {a g : WhirOtp.Memory}
    {inst : GoldPbsInstance} {out : GoldPbsOutput}
    (valid : WhirRadixRows.Valid c a g)
    (reg : WhirPbsRelation.Registered c (inst.toClaim out)) :
    GoldPbsCorrect inst out ∧ GoldPbsExtracts inst out := by
  have hcorr : GoldPbsCorrect inst out :=
    WhirPbsRelation.correct (x := inst.toClaim out) valid reg
  exact ⟨hcorr, (goldPbsExtracts_iff_correct inst out).mpr hcorr⟩

/-- A permissionless adaptive attacker + standalone No-PoW `v13` PBS verifier interaction
    with private coins `Tape`, unbounded coin-dependent step budget `budget : Tape → ℕ`,
    and public circuit registration (`WhirPbsRelation.Registered`) on the shared
    SHAKE256/SHA-512 oracle `InputIndexedOracle.law`. -/
structure NoPowPbsAdversary (Tape S : Type) [MeasurableSpace Tape] where
  coins : Measure Tape
  coinsProb : IsProbabilityMeasure coins
  /-- Unbounded adaptive/coin-dependent attacker oracle-step budget (no `≤ 2^128` cap). -/
  budget : Tape → ℕ
  /-- Submitted public TFHE PBS instance `(stride, key, input)`. -/
  instanceOf : Tape → GoldPbsInstance
  /-- Claimed TFHE PBS output ciphertext. -/
  claimedOf : Tape → GoldPbsOutput
  /-- Public PBS gate circuit dimensions & circuit compiled purely from public key + statement. -/
  r : ℕ
  m : ℕ
  k : ℕ
  circuitOf : Tape → WhirGateLayout.Circuit r m k
  registered : ∀ t, WhirPbsRelation.Registered (circuitOf t) ((instanceOf t).toClaim (claimedOf t))
  /-- Causal shared-SHAKE256/SHA-512 execution of attacker + No-PoW `v13` verifier. -/
  step : S → OracleMachine.Command S Bool
  init : Tape → S
  good : S → Prop
  /-- At initialization, `good` implies an already-valid PBS witness `(a, g)` (so any false
      PBS claim starts in `¬ good (init t)` without assuming falsehood externally). -/
  initialWitness : ∀ t, good (init t) →
    ∃ a g, WhirRadixRows.Valid (circuitOf t) a g
  /-- The No-PoW `v13` verifier never accepts in zero oracle queries. -/
  noImmediate : ∀ t, step (init t) ≠ .done true
  /-- Local No-PoW `v13` RBR transition checks whenever the submitted PBS claim is false. -/
  stepChecks : ∀ t, ¬ GoldPbsCorrect (instanceOf t) (claimedOf t) →
    WhirMachinePrefixes.Checks step good (fun _ : Unit => init t)
      (budget t) protocol13NoPowTotalRbrError

attribute [instance] NoPowPbsAdversary.coinsProb

local instance : MeasurableSpace (Option (SecurityExperiment.Event GoldPbsInstance GoldPbsOutput)) := ⊤
local instance : MeasurableSpace (SecurityExperiment.History GoldPbsInstance GoldPbsOutput) :=
  MeasurableSpace.pi

open scoped Classical

/-- Chronological `SecurityExperiment.History` emitted by a `NoPowPbsAdversary` run `(t, w)`. -/
def noPowHistory {Tape S : Type} [MeasurableSpace Tape]
    (adv : NoPowPbsAdversary Tape S) (tw : Tape × World) :
    SecurityExperiment.History GoldPbsInstance GoldPbsOutput
  | 0 =>
      let prim : SecurityExperiment.PrimitiveWork := ⟨0, 0, 0⟩
      some (.work .attacker ⟨prim, 0, 0, adv.budget tw.1⟩)
  | 1 =>
      let acc := decide
        ((WhirMachinePrefixes.past adv.step (adv.init tw.1) (adv.budget tw.1) tw.2).run.1 =
          .inr true)
      some (.submission (adv.instanceOf tw.1) (adv.claimedOf tw.1) acc)
  | _ + 2 => none

theorem noPowAccepted_measurable {Tape S : Type} [MeasurableSpace Tape]
    (adv : NoPowPbsAdversary Tape S) (t : Tape) :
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

theorem noPowHistory_measurable {Tape S : Type}
    [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape]
    (adv : NoPowPbsAdversary Tape S) :
    Measurable (noPowHistory adv) := by
  refine Measurable.of_eval fun n => ?_
  rcases n with _ | _ | n
  · have h0 : Measurable (fun t : Tape =>
        (some (.work .attacker ⟨⟨0, 0, 0⟩, 0, 0, adv.budget t⟩) :
          Option (SecurityExperiment.Event GoldPbsInstance GoldPbsOutput))) :=
      Measurable.of_discrete
    exact h0.comp measurable_fst
  · intro U _
    have hsplit :
        (fun tw : Tape × World => noPowHistory adv tw 1) ⁻¹' U =
        ⋃ t : Tape,
          ({t} ×ˢ (if (some (.submission (adv.instanceOf t) (adv.claimedOf t) true) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}
            else ∅)) ∪
          ({t} ×ˢ (if (some (.submission (adv.instanceOf t) (adv.claimedOf t) false) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}ᶜ
            else ∅)) := by
      ext ⟨t, w⟩
      simp only [noPowHistory, Set.mem_preimage, Set.mem_iUnion, Set.mem_union, Set.mem_prod,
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
      · exact noPowAccepted_measurable adv t
      · exact MeasurableSet.empty
    · refine (measurableSet_singleton t).prod ?_
      split_ifs
      · exact (noPowAccepted_measurable adv t).compl
      · exact MeasurableSet.empty
  · exact measurable_const

/-- Pushforward history distribution on `SecurityExperiment.History` for `adv`. -/
def noPowExperiment {Tape S : Type} [MeasurableSpace Tape]
    (adv : NoPowPbsAdversary Tape S) :
    Measure (SecurityExperiment.History GoldPbsInstance GoldPbsOutput) :=
  (adv.coins.prod law).map (noPowHistory adv)

theorem noPowHistory_totalSteps {Tape S : Type} [MeasurableSpace Tape]
    (adv : NoPowPbsAdversary Tape S) (tw : Tape × World) :
    SecurityExperiment.totalSteps .attacker (noPowHistory adv tw) = (adv.budget tw.1 : ENNReal) := by
  apply le_antisymm
  · apply iSup_le
    intro depth
    rcases depth with _ | _ | depth
    · simp [SecurityExperiment.prefixSteps]
    · simp [SecurityExperiment.prefixSteps, noPowHistory, SecurityExperiment.eventSteps]
    · have hsum :
          SecurityExperiment.prefixSteps .attacker (noPowHistory adv tw) (depth + 2) =
            adv.budget tw.1 := by
        unfold SecurityExperiment.prefixSteps
        rw [Finset.sum_range_succ']
        rw [Finset.sum_range_succ']
        have hzero :
            ∑ k ∈ Finset.range depth,
              (noPowHistory adv tw (k + 1 + 1)).elim 0 (SecurityExperiment.eventSteps .attacker) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rfl
        rw [hzero]
        simp [noPowHistory, SecurityExperiment.eventSteps]
      rw [hsum]
  · refine le_trans ?_ (le_iSup (fun d =>
      (SecurityExperiment.prefixSteps .attacker (noPowHistory adv tw) d : ENNReal)) 1)
    simp [SecurityExperiment.prefixSteps, noPowHistory, SecurityExperiment.eventSteps]

/-- Full 128-bit `SecurityExperiment.ExpectedWorkSecurity` theorem for standalone permissionless
    Protocol 13 (`v13 --no-pow`, `t_0 = 122, pow_bits = 0`) against `GoldPbsCorrect`
    (`CanonicalPBS.evaluate 8 5`), with unbounded randomized attacker budgets and zero trusted
    local PBS preparation. -/
theorem protocol13NoPow_expectedWorkSecurity_128
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (NoPowPbsAdversary Tape S) noPowExperiment GoldPbsCorrect 128 := by
  intro adv
  have hmeas := noPowHistory_measurable adv
  unfold SecurityExperiment.falseAcceptance SecurityExperiment.expectedAttackerWork noPowExperiment
  rw [Measure.map_apply hmeas (UnboundedHistorySecurity.historyBad_measurable GoldPbsCorrect),
    lintegral_map (by
      change Measurable (fun h : SecurityExperiment.History GoldPbsInstance GoldPbsOutput =>
        ⨆ depth, (SecurityExperiment.prefixSteps .attacker h depth : ENNReal))
      exact Measurable.iSup (UnboundedHistorySecurity.prefixWork_measurable .attacker)) hmeas]
  simp_rw [noPowHistory_totalSteps]
  let badSet : Set (Tape × World) :=
    noPowHistory adv ⁻¹' {h | SecurityExperiment.HistoryBad GoldPbsCorrect h}
  have hbadMeas : MeasurableSet badSet :=
    (UnboundedHistorySecurity.historyBad_measurable GoldPbsCorrect).preimage hmeas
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
  by_cases hcorr : GoldPbsCorrect (adv.instanceOf t) (adv.claimedOf t)
  · have hempty : Prod.mk t ⁻¹' badSet = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨time, inst, out, hsub, hfalse⟩ := hw
      rcases time with _ | _ | time
      · simp [noPowHistory] at hsub
      · simp only [noPowHistory, Option.some.injEq, SecurityExperiment.Event.submission.injEq] at hsub
        rcases hsub with ⟨rfl, rfl, _⟩
        exact hfalse hcorr
      · simp [noPowHistory] at hsub
    rw [hempty, measure_empty, mul_zero]
    exact bot_le
  · have hinitNotGood : ¬ adv.good (adv.init t) := by
      intro hgood
      obtain ⟨a, g, hval⟩ := adv.initialWitness t hgood
      exact hcorr (goldPbs_circuit_sound hval (adv.registered t)).1
    have hsub :
        Prod.mk t ⁻¹' badSet ⊆
        {w : World |
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
      intro w hw
      obtain ⟨time, inst, out, hsub, _⟩ := hw
      rcases time with _ | _ | time
      · simp [noPowHistory] at hsub
      · simp only [noPowHistory, Option.some.injEq, SecurityExperiment.Event.submission.injEq,
          decide_eq_true_eq] at hsub
        exact hsub.2.2
      · simp [noPowHistory] at hsub
    have hunit := protocol13NoPow_prefix_work_128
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

/-- Full 128-bit `SecurityExperiment.ExpectedWorkSecurity` knowledge-extraction theorem for
    standalone permissionless Protocol 13 (`v13 --no-pow`, `t_0 = 122, pow_bits = 0`) against
    `GoldPbsExtracts` (`CanonicalPBS.extract 8 5` & `CanonicalPBS.Relation 8 5`). -/
theorem protocol13NoPow_expectedWorkSecurity_knowledge_128
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (NoPowPbsAdversary Tape S) noPowExperiment GoldPbsExtracts 128 := by
  rw [goldPbsExtracts_eq_correct]
  exact protocol13NoPow_expectedWorkSecurity_128 Tape S

/-- Concrete 122-query (`pow_bits = 0`) single-round Role-0 coset-agreement probability bound:
    on a `(19/40)` Beyond-Johnson agreement fraction (`log_inv_rate = 2`), `122` No-PoW coset
    draws directly achieve `((19 : ℚ) / 40) ^ 122 ≤ 1 / 2^131` with zero PoW grinding. -/
theorem role0_round0_noPow_122_query_bound (tr : Transcript)
    {bits : ℕ} (fits : bits ≤ 64) (allowed : Finset (Fin (2 ^ bits)))
    (hfar : (allowed.card : ℚ) / 2 ^ bits ≤ round7AgreementUpper 2) :
    law {w | ∀ j ∈ noPowPositions tr bits 122 w, j ∈ allowed.image Fin.val} ≤
      ENNReal.ofReal (((1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) : ℚ) : ℝ) := by
  have hsub :
      {w | ∀ j ∈ noPowPositions tr bits 122 w, j ∈ allowed.image Fin.val} ⊆
      {w | successNoPow allowed (observeNoPow (noPowQueryInput tr 122) 122 w)} := by
    intro w hw j
    have hw' : ∀ k ∈ noPowPositions tr bits 122 w, k ∈ allowed.image Fin.val := hw
    rw [noPowPositions_eq] at hw'
    have mem := hw' _ (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp mem
    exact (Fin.ext he : a = _) ▸ ha
  refine (measure_mono hsub).trans ((single_trial_noPow _ 122 fits allowed).trans ?_)
  apply ofReal_rat_le_of_le
  have hpow : noPowBudget 122 bits allowed.card ≤ (round7AgreementUpper 2) ^ 122 := by
    unfold noPowBudget
    exact pow_le_pow_left₀ (by positivity) hfar _
  have hnum : (round7AgreementUpper 2) ^ 122 ≤ (1 : ℚ) / ((2 ^ 131 : ℕ) : ℚ) := by
    unfold round7AgreementUpper
    norm_num
  exact hpow.trans hnum

/-- Summary calibration certificate comparing standalone No-PoW Protocol 13 (`t_0 = 122`,
    `pow_bits = 0`) against the 544-query Protocol-12 baseline: `122 < 544` initial queries
    (`357` Role-0 + `212` Role-2 total cosets vs `4 * 544 = 2176`), `pow_bits = 0`, and
    128-bit `ExpectedWorkSecurity` for both functional PBS correctness and trace extraction. -/
theorem calibrated_122_noPow_work_128
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    mainNoPowSchedule.queries.head? = some 122 ∧
    keyNoPowSchedule.queries.head? = some 122 ∧
    mainNoPowSchedule.queries.sum = 357 ∧
    keyNoPowSchedule.queries.sum = 212 ∧
    protocol13NoPowTotalRbrError + WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) ∧
    SecurityExperiment.ExpectedWorkSecurity
      (NoPowPbsAdversary Tape S) noPowExperiment GoldPbsCorrect 128 ∧
    SecurityExperiment.ExpectedWorkSecurity
      (NoPowPbsAdversary Tape S) noPowExperiment GoldPbsExtracts 128 :=
  ⟨rfl, rfl, noPow_schedules_valid.2.2.2.2.1, noPow_schedules_valid.2.2.2.2.2,
    protocol13NoPow_candidate_ledger_129,
    protocol13NoPow_expectedWorkSecurity_128 Tape S,
    protocol13NoPow_expectedWorkSecurity_knowledge_128 Tape S⟩

end

end FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity
