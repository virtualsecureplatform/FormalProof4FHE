module

public import FormalProof4FHE.HasteBoots.NativeBabyBearComparisonCutoff
public import FormalProof4FHE.HasteBoots.CanonicalPBSApplicationKnowledge
import all Init.Data.String.Defs
import all FormalProof4FHE.HasteBoots.NativeBabyBearComparisonCutoff

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearProfiledSoundness

open NativeBabyBearComparisonCutoff
open InputIndexedOracle (Input World law)
open NativeFields (BabyBear babyBearModulus)
open OracleProgram (Program run)
open NativeBabyBearLinearRisk (canonicalRadixDigitCount)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open MeasureTheory
open ClosedByteMachine (Instruction Tape State take initialise)
open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget)

open NativeBabyBearLinearRisk (LinearRelations linearBinding) in
open NativeBrakedownCalibration (Role) in
/-- A radix check whose trusted transcript profile comes from setup. -/
structure ProfiledRadixLinearContext (profile : World → Digest) where
  fieldFuel : ℕ
  sourceRole : Role
  isSource : sourceRole = .source ∨ sourceRole = .finalSource
  parent : World → NativeTranscript.Transcript
  roots : World → NativePrefixCodec.Vector NativeCanonicalLookupWire.Source
  relations : ∀ world, LinearRelations (roots world).val.length
  framed : ∀ world, NativeTranscriptFraming.Framed (parent world)
  trusted : ∀ world, (parent world).profile = profile world
  fits : ∀ world, (NativeBabyBearLinearMessage.codec.encode (linearBinding (roots world) (relations world))).length <
    TranscriptFrame.lengthLimit

open NativeBrakedownCalibration (Role) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearRadixProgram (radixLayoutAt radixLinearBinding_fits) in
/-- The work bound uses the roots and relation packet of the reached radix
check, computed from its commitment inputs in each oracle world. -/
def ProfiledRadixLinearContext.ofRadix (profile : World → Digest) (fieldFuel : ℕ)
    (sourceRole : Role) (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (bits : ℕ) (positive : 0 < bits) (small : canonicalRadixDigitCount bits positive ≤ 7)
    (parent : World → NativeTranscript.Transcript) (parameters : World → BatchParameters) (input : World → Digest)
    (digits borrows : World → List Digest)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (trusted : ∀ world, (parent world).profile = profile world) :
    ProfiledRadixLinearContext profile :=
  let layout := fun world => radixLayoutAt (parameters world) bits positive (input world) (digits world) (borrows world) world
  { fieldFuel := fieldFuel
    sourceRole := sourceRole
    isSource := isSource
    parent := parent
    roots := fun world => (layout world).roots small
    relations := fun world => (layout world).relations small (2 ^ bits)
    framed := framed
    trusted := trusted
    fits := fun world => radixLinearBinding_fits (layout world) small (2 ^ bits) }

open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearRadixProgram (finalMaskCommitmentProgram) in
/-- The final linear context takes its input root from the same mask
commitment program used by the verifier in each oracle world. -/
def ProfiledRadixLinearContext.ofFinalMask (profile : World → Digest) (fieldFuel : ℕ)
    (parent : World → NativeTranscript.Transcript) (parameters : World → BatchParameters)
    (mask : World → Fin 1024 → BabyBear) (digits borrows : World → List Digest)
    (framed : ∀ world, NativeTranscriptFraming.Framed (parent world))
    (trusted : ∀ world, (parent world).profile = profile world) :
    ProfiledRadixLinearContext profile :=
  have small : canonicalRadixDigitCount 5 (by decide) ≤ 7 := by
    have cap := NativeBabyBearLinearRisk.canonicalRadixLinearRoots_le 5 (Or.inl rfl) (by decide)
    omega
  ProfiledRadixLinearContext.ofRadix profile fieldFuel .finalSource (Or.inr rfl) 5 (by decide) small
    parent parameters (fun world => (run (finalMaskCommitmentProgram (mask world)) world).run.1)
    digits borrows framed trusted

open NativeBabyBearLinearRisk (linearBinding bindLinearParent linearReferenceSources ReachedLinearStop) in
open NativeBrakedownCalibration (left roleVariables) in
def ProfiledRadixLinearContext.StopAt {A : Type} {profile : World → Digest}
    (context : ProfiledRadixLinearContext profile) (ambient : Program A) (world : World) (dummy : Digest)
    (position : ℕ) : Prop :=
  Nonempty (ReachedLinearStop ambient world position context.fieldFuel
    (left .babyBear context.sourceRole + (roleVariables .babyBear context.sourceRole -
      left .babyBear context.sourceRole)) (by decide)
    (bindLinearParent (context.parent world) (linearBinding (context.roots world) (context.relations world)))
    ((context.relations world).val.map Subtype.val)
    (linearReferenceSources ambient world context.sourceRole context.isSource dummy (context.roots world).val.get))

open NativeBabyBearRadixProgram (RadixLinearContext radixLayoutAt) in
open NativeBabyBearLinearRisk (CanonicalRadixLayout ReachedLinearStop bindLinearParent linearBinding linearReferenceSources) in
open NativeBrakedownCalibration (left roleVariables) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBrakedownCalibration (Role) in
/-- A classifier may fix the profile and its input functions for the world
being classified. Its stopping witness transfers when those inputs agree
with the profiled check at that world. -/
theorem ProfiledRadixLinearContext.stopAt_ofRadix_of_fixed {A : Type}
    {profile : World → Digest} {fixedProfile : Digest} (ambient : Program A) (world : World)
    (dummy : Digest) (position actualFuel cap : ℕ) (fuelFits : actualFuel ≤ cap)
    (role : Role) (source : role = .source ∨ role = .finalSource)
    (bits : ℕ) (positive : 0 < bits) (small : canonicalRadixDigitCount bits positive ≤ 7)
    (parent fixedParent : World → NativeTranscript.Transcript)
    (parameters fixedParameters : World → BatchParameters) (input fixedInput : World → Digest)
    (digits fixedDigits borrows fixedBorrows : World → List Digest)
    (framed : ∀ w, NativeTranscriptFraming.Framed (parent w))
    (trusted : ∀ w, (parent w).profile = profile w)
    (fixedFramed : ∀ w, NativeTranscriptFraming.Framed (fixedParent w))
    (fixedTrusted : ∀ w, (fixedParent w).profile = fixedProfile)
    (parentEq : fixedParent world = parent world)
    (parametersEq : fixedParameters world = parameters world)
    (inputEq : fixedInput world = input world)
    (digitsEq : fixedDigits world = digits world)
    (borrowsEq : fixedBorrows world = borrows world)
    (stopped : (RadixLinearContext.ofRadix fixedProfile actualFuel role source bits positive small
      fixedParent fixedParameters fixedInput fixedDigits fixedBorrows fixedFramed fixedTrusted).StopAt
      ambient world dummy position) :
    (ProfiledRadixLinearContext.ofRadix profile cap role source bits positive small
      parent parameters input digits borrows framed trusted).StopAt ambient world dummy position := by
  have larger := NativeBabyBearComparisonCutoff.RadixLinearContext.stopAt_of_moreFuel _ ambient world dummy
    position cap fuelFits stopped
  have layoutEq :
      radixLayoutAt (fixedParameters world) bits positive (fixedInput world) (fixedDigits world) (fixedBorrows world) world =
        radixLayoutAt (parameters world) bits positive (input world) (digits world) (borrows world) world := by
    rw [parametersEq, inputEq, digitsEq, borrowsEq]
  let stops (transcript : NativeTranscript.Transcript)
      (layout : CanonicalRadixLayout (canonicalRadixDigitCount bits positive)) : Prop :=
    Nonempty (ReachedLinearStop ambient world position cap
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) (by decide)
      (bindLinearParent transcript (linearBinding (layout.roots small) (layout.relations small (2 ^ bits))))
      ((layout.relations small (2 ^ bits)).val.map Subtype.val)
      (linearReferenceSources ambient world role source dummy (layout.roots small).val.get))
  have fixedStop : stops (fixedParent world)
      (radixLayoutAt (fixedParameters world) bits positive (fixedInput world) (fixedDigits world) (fixedBorrows world) world) :=
    larger
  rw [parentEq, layoutEq] at fixedStop
  exact fixedStop

open NativeBabyBearLinearRisk (linearReadHeader) in
open NativeBabyBearLookupRegistry (ScalarHealingGood) in
/-- The two blind checks and the final mask check share the reached
verifier log and its linear-read cap. -/
theorem comparisonProfiled_radixStops_le_work {A : Type} (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ)
    (verify : ComparisonProfiledSetup → State → Program A) (dummy : Digest)
    (checks : Fin 3 → ProfiledRadixLinearContext
      (fun world => (run (comparisonProfiledSetup queries key) world).run.1.parent.profile))
    (budget : ∀ world,
      let setup := (run (comparisonProfiledSetup queries key) world).run.1
      let state := (run (take code (publicData setup) fuel (initialise code privateData)) world).run.1
      LookupFactorKeyBudget (verify setup state) world linearReadHeader (2 ^ 64)) :
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let work := ∫⁻ world, ClosedByteMachineWork.lifetimeWork code
      (publicData (run (comparisonProfiledSetup queries key) world).run.1) privateData world ∂law
    law (⋃ check : Fin 3, ⋃ position : ℕ, {world | ScalarHealingGood ambient world dummy ∧
      (checks check).StopAt ambient world dummy position}) ≤ (3 / (2 : ENNReal)^153) * work := by
  intro ambient work
  let event (check : Fin 3) := ⋃ position : ℕ, {world | ScalarHealingGood ambient world dummy ∧
    (checks check).StopAt ambient world dummy position}
  have bounded (check : Fin 3) : law (event check) ≤ (1 / (2 : ENNReal)^153) * work := by
    let ctx := checks check
    exact comparisonProfiled_linearStops_le_work queries key code publicData privateData fuel ctx.fieldFuel verify
      dummy ctx.sourceRole ctx.isSource ctx.parent ctx.roots ctx.relations ctx.framed ctx.trusted ctx.fits budget
  refine (measure_iUnion_le event).trans ((ENNReal.tsum_le_tsum bounded).trans ?_)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, div_eq_mul_inv, one_mul, mul_assoc, le_refl]

open MeasureTheory in
open NativeBabyBearLookupLogBudget (lookupFactorReadScore) in
open NativeBabyBearLookupRegistry (runVerifierStages) in
open NativeBabyBearRadixProgram (radixParentAfter babyBearKeySwitchKnownInputReadHeader
  babyBearKeySwitchKnownInputLabel babyBearKeySwitchKnownInputBytes babyBearKeySwitchKnownInputWords
  BabyBearKnownInputStop babyBearKeySwitchKnownInputStages_reached babyBearKeySwitchKnownInputBindingStage_result
  babyBearKeySwitchKnownInputBindingStage_coverage babyBearKeySwitchKnownInputBytes_fit
  babyBearKeySwitchKnownInputOpening_reachedStop babyBearKnownInputStopsOnFiber_le_charge) in
open NativeBabyBearLookupTerminal (SourceBatchCalibration) in
/-- Charge a known-input mismatch from a reached stage execution whose
log is included in the joint experiment. -/
theorem comparisonProfiled_knownInputCharge_ofReached (trace : KnownInputTrace)
    (ambient : Program (Option NativeTranscript.Transcript))
    (start : World → NativeTranscript.Transcript) (profile : World → NativeRootMessage.Digest) (dummy : NativeRootMessage.Digest)
    (parentValid : ∀ world,
      let parent := radixParentAfter trace.earlier start world
      NativeTranscriptFraming.Framed parent ∧ parent.profile = profile world)
    (profileAt : ∀ position world input,
      CausalStreamExposure.firstRead OracleProgramMachine.step
        (OracleProgram.runPrefix position ambient world).run = some input →
      comparisonProfileAt (OracleProgram.runPrefix position ambient world).run.2 = profile world)
    (calibrated : ∀ world,
      world ∈ KnownInputMismatch ambient (profile world) dummy (trace.agrees ambient dummy) →
      SourceBatchCalibration .finalSource (trace.parameters world))
    (reachedStages : ∀ world,
      world ∈ KnownInputMismatch ambient (profile world) dummy (trace.agrees ambient dummy) →
      let initial := start world
      let stages := runVerifierStages (trace.stages world) initial
      ∃ returned, (run stages world).run.1 = some returned ∧
        (run stages world).run.2.Sublist (run ambient world).run.2) :
    InputIndexedOracle.law {world | world ∈ KnownInputMismatch ambient (profile world) dummy (trace.agrees ambient dummy)} ≤
      ∫⁻ world, ∑' position : ℕ,
        lookupFactorReadScore babyBearKeySwitchKnownInputReadHeader (1 / (2 : ENNReal)^216)
          (OracleProgram.runPrefix position ambient world).run ∂InputIndexedOracle.law := by
  let event : Set World := {world | world ∈ KnownInputMismatch ambient (profile world) dummy (trace.agrees ambient dummy)}
  let parent := radixParentAfter trace.earlier start
  let source := fun world =>
    (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (trace.parameters world)), trace.root world)
  let bound := fun world => NativeTranscript.appendBytes (parent world) babyBearKeySwitchKnownInputLabel
    (babyBearKeySwitchKnownInputBytes (source world).1 (trace.root world) (babyBearKeySwitchKnownInputWords (trace.mask world)))
  let reached (position : ℕ) : Set World := {world | world ∈ event ∧
    Nonempty (BabyBearKnownInputStop ambient world position trace.fieldFuel (bound world) dummy
      (trace.mask world) (source world))}
  have cover : event ⊆ ⋃ position, reached position := by
    intro world member
    obtain ⟨returned, accepted, included⟩ := reachedStages world member
    have wrong := member.2.1
    have good := member.2.2.1
    have noOpening := member.2.2.2
    let initial := start world
    have fits := trace.responsesFit_of_acceptance world initial returned (calibrated world member) accepted
    obtain ⟨input, boundAt, output, entered, boundRun, opened, retained, _⟩ :=
      babyBearKeySwitchKnownInputStages_reached ambient world (trace.mask world) (trace.parameters world)
        trace.fieldFuel trace.openingFuel (trace.root world) (trace.opening world) (trace.earlier world)
        (trace.following world) initial returned accepted included
    have parentEq : parent world = input := by
      change (run (runVerifierStages (trace.earlier world) initial) world).run.1.getD initial = input
      rw [entered]
      rfl
    have valid := parentValid world
    change NativeTranscriptFraming.Framed (parent world) ∧ (parent world).profile = profile world at valid
    rw [parentEq] at valid
    obtain ⟨_, _, framing, same⟩ := babyBearKeySwitchKnownInputBindingStage_coverage (trace.parameters world)
      (trace.root world) (babyBearKeySwitchKnownInputWords (trace.mask world)) input world valid.1
      (fun context => babyBearKeySwitchKnownInputBytes_fit (trace.mask world) context (trace.root world))
    have boundProfile := (same boundAt boundRun).trans valid.2
    have boundEq : boundAt = bound world := by
      apply Option.some.inj
      refine boundRun.symm.trans ?_
      simpa only [bound, parentEq] using babyBearKeySwitchKnownInputBindingStage_result (trace.parameters world)
        (trace.root world) (babyBearKeySwitchKnownInputWords (trace.mask world)) input world
    obtain ⟨position, stop⟩ := babyBearKeySwitchKnownInputOpening_reachedStop ambient world dummy (trace.mask world)
      (trace.parameters world) trace.fieldFuel trace.openingFuel (trace.root world) (trace.opening world) boundAt output
      (framing.2 boundAt boundRun) (calibrated world member) fits good opened retained
      (boundProfile.symm ▸ noOpening) (Ne.symm wrong)
    exact Set.mem_iUnion.mpr ⟨position, member, boundEq ▸ stop⟩
  have sameProfile (position : ℕ) (world other : World) (input : Input)
      (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position ambient) other).run =
        (ParentFactorFiber.extend (OracleProgram.runPrefix position ambient) world).run)
      (selected : CausalStreamExposure.firstRead OracleProgramMachine.step
        (OracleProgram.runPrefix position ambient world).run = some input) :
      (parent world).profile = (parent other).profile := by
    have packet := ParentFactorFiber.old_packet (OracleProgram.runPrefix position ambient) world other fiber
    have otherSelected := selected
    rw [← packet] at otherSelected
    have digestEq := congrArg (fun p => comparisonProfileAt p.2) packet
    exact (parentValid world).2.trans ((profileAt position world input selected).symm.trans
      (digestEq.symm.trans ((profileAt position other input otherSelected).trans (parentValid other).2.symm)))
  exact (measure_mono cover).trans
    (babyBearKnownInputStopsOnFiber_le_charge ambient dummy trace.root trace.mask trace.parameters trace.fieldFuel parent bound
      (fun world => (parentValid world).1) sameProfile reached
      (fun _ world _ => babyBearKeySwitchKnownInputBindingStage_result (trace.parameters world) (trace.root world)
        (babyBearKeySwitchKnownInputWords (trace.mask world)) (parent world) world)
      (fun _ _ member => member.2) (fun _ _ member => (member.1.2.2.1).roots)
      (fun _ _ member => (member.1.2.2.1).coverage) (fun _ _ member => (member.1.2.2.1).receipt))

theorem comparisonProfiled_profileAt_firstRead_position {A : Type} (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : ComparisonProfiledSetup → State → Program A)
    (position : ℕ) (world : World) (input : Input) :
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    CausalStreamExposure.firstRead OracleProgramMachine.step
      (OracleProgram.runPrefix position ambient world).run = some input →
    comparisonProfileAt (OracleProgram.runPrefix position ambient world).run.2 =
      (run (comparisonProfiledSetup queries key) world).run.1.parent.profile := by
  intro ambient selected
  obtain ⟨first, numbered⟩ := ProgramStreamReadCoverage.first ambient world position input selected
  exact (congrArg (fun n => comparisonProfileAt (OracleProgram.runPrefix n ambient world).run.2) numbered.symm).trans
    (comparisonProfileAt_firstRead queries key code publicData privateData fuel verify world input first)

open ClosedByteMachineRootBudget (inputWork) in
open NativeBabyBearLookupRegistry (ScalarHealingGood ComparisonSchedule ScalarHealingGeometry ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (compressionReadHeader reciprocalReadHeader EqualityKeyBudget lookupFactorReadScore) in
open ClosedByteMachineBabyBearFieldWork (roleRate) in
open NativeBabyBearLinearRisk (linearReadHeader) in
open NativeBabyBearRadixProgram in
/-- The concrete profiled comparison events satisfy the complete probability
budget once the checked schedule classifies accepted wrong outputs. -/
theorem comparisonProfiled_work_128_of_schedule_classification (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ)
    (verify : ComparisonProfiledSetup → State → Program (Option NativeTranscript.Transcript))
    (dummy : Digest) (rotations : Fin 728 → Fin 2048)
    (expected : NativePublic.Ciphertext babyBearModulus 728)
    (choose : (ComparisonProfiledSetup × State) → ComparisonSchedule)
    (algebra : ComparisonAlgebraCoverage (comparisonProfiledHandoff queries key code publicData privateData fuel) choose)
    (leftGeometry : ScalarHealingGeometry algebra.leftParams)
    (rightGeometry : ScalarHealingGeometry algebra.rightParams)
    (finalGeometry : ScalarHealingGeometry algebra.finalParams)
    (leftRoles : leftGeometry.source = .source ∧ leftGeometry.helper = .helper)
    (rightRoles : rightGeometry.source = .source ∧ rightGeometry.helper = .helper)
    (finalRoles : finalGeometry.source = .finalSource ∧ finalGeometry.helper = .finalHelper)
    (leftSize : algebra.leftParams.dimension.val ≤ 63) (rightSize : algebra.rightParams.dimension.val ≤ 63)
    (finalSize : algebra.finalParams.dimension.val ≤ 63)
    (extra : ℕ) (extraCap : extra ≤ 2 ^ 16)
    (trace : KnownInputTrace)
    (checks : Fin 3 → ProfiledRadixLinearContext
      (fun world => (run (comparisonProfiledSetup queries key) world).run.1.parent.profile))
    (descriptorCap : (NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries)).length ≤ 2 ^ 64) :
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let work := ∫⁻ world, ClosedByteMachineWork.lifetimeWork code
      (publicData (run (comparisonProfiledSetup queries key) world).run.1) privateData world ∂law
    let fields : ENNReal := (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) +
      (114 * roleRate .source + 66 * roleRate .finalSource)
    (∀ world,
      let setup := (run (comparisonProfiledSetup queries key) world).run.1
      let state := (run (take code (publicData setup) fuel (initialise code privateData)) world).run.1
      let verifier := verify setup state
      let log := (run verifier world).run.2
      (log.length ≤ 2 ^ 64 ∧ inputWork log ≤ 2 ^ 132) ∧
      LookupFactorKeyBudget verifier world reciprocalReadHeader (2 ^ 23) ∧
      OpeningCoverage verifier world setup.parent.profile fields 87 ∧ BatchCoverage verifier world 141) →
    let attacker := comparisonProfiledHandoff queries key code publicData privateData fuel
    let profile : World → Digest := fun world => (run (comparisonProfiledSetup queries key) world).run.1.parent.profile
    let wrong : Set World := {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some expected}
    let history : Set World := {world | ¬ ScalarHealingGood ambient world dummy}
    let openings : Set World := {world | (∃ returned, (run ambient world).run.1 = some returned) ∧
      SharedOpeningFailure ambient world (profile world) dummy}
    let endpoint : Set World := {world | world ∈ babyBearBlindRotationEndpointFailure ambient (profile world) dummy rotations}
    let ntt : Set World := {world | world ∈ babyBearNttArithmeticFailure ambient (profile world) dummy
      (babyBearNttRootsAt dummy 3) (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val))
      babyBearKeySwitchNttTransform}
    let products := ((BabyBearMonomialArithmeticFailure ambient dummy rotations ∪
      BabyBearPbsHadamardArithmeticFailure ambient dummy) ∪ BabyBearProductArithmeticFailure ambient dummy) ∪
      BabyBearExtractionArithmeticFailure ambient dummy 728
    let linear := ⋃ check : Fin 3, ⋃ position : ℕ, {world | ScalarHealingGood ambient world dummy ∧
      (checks check).StopAt ambient world dummy position}
    let known : Set World := {world | world ∈ KnownInputMismatch ambient (profile world) dummy (trace.agrees ambient dummy)}
    let remaining := comparisonAdaptiveAlgebraFailures attacker choose algebra.sizes ambient dummy ∪ known
    (∀ world,
      let setup := (run (comparisonProfiledSetup queries key) world).run.1
      let state := (run (take code (publicData setup) fuel (initialise code privateData)) world).run.1
      let verifier := verify setup state
      (LookupFactorKeyBudget verifier world compressionReadHeader (2 ^ 23) ∧
        LookupFactorKeyBudget verifier world reciprocalReadHeader (2 ^ 18)) ∧
      ScalarKeyBudget verifier world (189 + extra) ∧
      ∀ n, n ≤ 63 → EqualityKeyBudget verifier world n (15 + extra)) →
    law known ≤ (∫⁻ world, ∑' position : ℕ,
      lookupFactorReadScore babyBearKeySwitchKnownInputReadHeader (1 / (2 : ENNReal)^216)
        (OracleProgram.runPrefix position ambient world).run ∂law) →
    wrong ⊆ ((((((history ∪ openings) ∪ endpoint) ∪ ntt) ∪ products) ∪ TransferFailure ambient) ∪ linear) ∪ remaining →
    (2 : ENNReal)^128 * law wrong ≤ work := by
  intro ambient work fields covered attacker profile wrong history openings endpoint ntt products linear known remaining
    keys knownCharge classified
  have observations := fun world => (covered world).1.1
  have stopped := comparisonProfiled_radixStops_le_work queries key code publicData privateData fuel verify dummy checks
    (fun world => (LookupFactorKeyBudget.log _ world linearReadHeader).weaken (observations world))
  have knownCap := comparisonProfiled_cappedFirstRead_le_work queries key code publicData privateData fuel verify
    babyBearKeySwitchKnownInputReadHeader (fun world =>
      (LookupFactorKeyBudget.log _ world _).weaken (observations world))
  have knownBound : law known ≤ (1 / (2 : ENNReal)^153) * work :=
    le_trans knownCharge knownCap
  have algebraBound := comparisonProfiled_radixAlgebra_le_work queries key code publicData privateData fuel extra
    verify choose algebra.sizes dummy algebra.leftParams algebra.rightParams algebra.finalParams
    leftGeometry rightGeometry finalGeometry leftRoles rightRoles finalRoles leftSize rightSize finalSize extraCap
    (2 ^ 23) (2 ^ 18) le_rfl le_rfl (fun world => (keys world).1) (fun world => (keys world).2.1)
    (fun world n bound => (keys world).2.2 n bound) algebra.fixed
  have residual := (measure_union_le _ known).trans (add_le_add algebraBound knownBound)
  change law remaining ≤
    (((1 / (2 : ENNReal)^170 + 1 / 2^160) + 1 / 2^130) + (1 / 2^152 + 1 / 2^136)) * work +
      (1 / (2 : ENNReal)^153) * work at residual
  rw [← add_mul] at residual
  have finite : (((1 / (2 : NNReal)^170 + 1 / 2^160) + 1 / 2^130) + (1 / 2^152 + 1 / 2^136)) +
      1 / 2^153 ≤ 1 / 2^129 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num
  have rate : (((1 / (2 : ENNReal)^170 + 1 / 2^160) + 1 / 2^130) + (1 / 2^152 + 1 / 2^136)) +
      1 / 2^153 ≤ 1 / 2^129 := by
    simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
      ENNReal.coe_div (by positivity : (2 : NNReal)^170 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^160 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^130 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^152 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^136 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^153 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^129 ≠ 0)] using ENNReal.coe_le_coe.mpr finite
  exact comparisonProfiled_work_128_of_classification queries key code publicData privateData fuel
    verify dummy rotations expected linear remaining descriptorCap covered stopped
    (residual.trans (mul_le_mul' rate le_rfl)) classified

open NativeTranscript (Transcript) in
open NativeBabyBearLookupRegistry (ComparisonSchedule runVerifierStages ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (Entries InputBytes EqualityKeyBudget compressionReadHeader reciprocalReadHeader
  SurroundingEntries ComparisonCompressionCoverage comparisonSchedule_compression_key_budget_filtered
  comparisonSchedule_reciprocal_key_budget_filtered comparisonSchedule_scalar_key_budget_reached_filtered
  comparisonSchedule_equality_key_budget_reached_filtered) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearDecodeBoundCiphertexts babyBearBoundScheduleProgram
  OpeningCoverage BatchCoverage ComparisonRadixStreamBudgets) in
open NativeBabyBearPbsExecution (LookupObservationLimits schedule_observations_le) in
/-- Lift the reached schedule's bounds through the native ciphertext decoder
and optional schedule constructor, preserving the accepting opening order. -/
theorem profiledBoundSchedule_verifier_budgets
    (binding : NativeBabyBearKeySwitchBinding.Binding) (start : Transcript)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule)
    (profile : Digest) (fields : ENNReal) (historyCaps streamCaps : SurroundingEntries)
    (historyExtra extra : ℕ) (historyLimit : historyExtra ≤ 2 ^ 60) (extraLimit : extra ≤ 2 ^ 16) (world : World)
    (covered : ∀ (decoded : BabyBearBoundCiphertexts 728 binding) (schedule : ComparisonSchedule),
        babyBearDecodeBoundCiphertexts 728 binding = some decoded →
        construct decoded = some schedule →
        let program := runVerifierStages schedule.stages start
        ComparisonCompressionCoverage schedule start world historyCaps historyExtra ∧
        LookupObservationLimits schedule.leftHalf ∧ LookupObservationLimits schedule.rightHalf ∧
        LookupObservationLimits schedule.finalLookup ∧
        InputBytes program world (2 ^ 132) ∧ OpeningCoverage program world profile fields 87 ∧
        BatchCoverage program world 141 ∧
        ComparisonRadixStreamBudgets schedule start world streamCaps extra) :
    let verify := babyBearBoundScheduleProgram 728 binding start construct
    (Entries verify world (2 ^ 64) ∧ InputBytes verify world (2 ^ 132)) ∧
    OpeningCoverage verify world profile fields 87 ∧ BatchCoverage verify world 141 ∧
    (LookupFactorKeyBudget verify world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget verify world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget verify world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget verify world n (15 + extra) := by
  intro verify
  let Budget (program : Program (Option Transcript)) : Prop :=
    (Entries program world (2 ^ 64) ∧ InputBytes program world (2 ^ 132)) ∧
    OpeningCoverage program world profile fields 87 ∧ BatchCoverage program world 141 ∧
    (LookupFactorKeyBudget program world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget program world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget program world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget program world n (15 + extra)
  change Budget verify
  have reject : Budget (.pure none) := by
    have entries : Entries (.pure (none : Option Transcript)) world (2 ^ 64) := Nat.zero_le _
    refine ⟨⟨entries, Nat.zero_le _⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩, ?_, ?_⟩
    · exact ClosedByteMachineBabyBearFieldWork.OpeningKeyBudget.pure _ _ _ _
    · exact NativeBabyBearSingleIndexCut.ColumnKeyBudget.pure _ _ _
    · intro returned impossible
      cases impossible
    · exact NativeBabyBearBatchIndexKey.KeyBudget.pure _ _ _
    · intro returned impossible
      cases impossible
    · exact (ScalarKeyBudget.pure _ world).weaken (Nat.zero_le _)
    · intro n _
      exact (EqualityKeyBudget.pure _ world n).weaken (Nat.zero_le _)
  unfold verify babyBearBoundScheduleProgram
  cases decodedAt : babyBearDecodeBoundCiphertexts 728 binding with
  | none => exact reject
  | some decoded =>
    cases made : construct decoded with
    | none => rw [Option.bind_some, made]; exact reject
    | some schedule =>
      rw [Option.bind_some, made]
      obtain ⟨coverage, left, right, final, bytes, opening, batch, streams⟩ := covered decoded schedule decodedAt made
      have entries := schedule_observations_le schedule start world historyCaps historyExtra coverage historyLimit left right final
      have compression := comparisonSchedule_compression_key_budget_filtered schedule start world
        streamCaps extra historyCaps historyExtra coverage streams.compression
      have reciprocal := comparisonSchedule_reciprocal_key_budget_filtered schedule start world
        streamCaps extra historyCaps historyExtra coverage streams.reciprocal
      have fuelLeft := left.lookupFuel
      have fuelRight := right.lookupFuel
      have fuelFinal := final.lookupFuel
      refine ⟨⟨entries, bytes⟩, opening, batch, ⟨compression.weaken ?_, reciprocal.weaken ?_⟩,
        comparisonSchedule_scalar_key_budget_reached_filtered schedule start world streamCaps extra historyCaps historyExtra
          coverage streams.scalar, ?_⟩
      · omega
      · omega
      · intro n dimension
        exact comparisonSchedule_equality_key_budget_reached_filtered schedule start world n
          streamCaps extra historyCaps historyExtra coverage (streams.equality n dimension)

open NativeBabyBearLookupRegistry (ComparisonSchedule) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearBoundScheduleProgram) in
/-- Run the verifier's profile-envelope check before decoding the bound
ciphertexts and invoking the checked schedule. -/
noncomputable def comparisonProfiledScheduleVerifier (queries : Fin 4 → Usize) (setup : ComparisonProfiledSetup)
    (claimed : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule) :
    Program (Option NativeTranscript.Transcript) :=
  OracleProgram.bind (comparisonProfiledVerifierStart queries setup.parent.profile claimed) fun start =>
    match start with
    | none => .pure none
    | some parent => babyBearBoundScheduleProgram 728 binding parent construct

open NativeBabyBearLookupRegistry (ComparisonSchedule) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearBoundScheduleProgram) in
/-- The successful envelope reproduces the published parent and emits its
two descriptor hashes before the schedule. Rejection only checks the digest. -/
theorem comparisonProfiledScheduleVerifier_run (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (claimed : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule) (world : World) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    (run (comparisonProfiledScheduleVerifier queries setup claimed binding construct) world).run =
      let input := NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries)
      let seen := NativeTranscript.Observation.hash input (List.ofFn setup.parent.profile)
      if claimed = setup.parent.profile then
        let result := (run (babyBearBoundScheduleProgram 728 binding setup.parent construct) world).run
        (result.1, [seen, seen] ++ result.2)
      else (none, [seen]) := by
  classical
  intro setup
  let input := NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries)
  have published : InputIndexedOracle.sha512 world input = setup.parent.profile := by
    change InputIndexedOracle.sha512 world input =
      (run (comparisonProfiledSetup queries key) world).run.1.parent.profile
    rw [comparisonProfiledSetup_run]
    rfl
  rw [comparisonProfiledScheduleVerifier, OracleProgram.run_bind, ObservationReplay.run_bind]
  have parent := comparisonProfiledVerifierStart_replays_setup queries key claimed world
  change (run (comparisonProfiledVerifierStart queries setup.parent.profile claimed) world).run.1 =
    (if claimed = setup.parent.profile then some setup.parent else none) at parent
  have history := congrArg Prod.snd (comparisonProfiledVerifierStart_run queries setup.parent.profile claimed world)
  change (run (comparisonProfiledVerifierStart queries setup.parent.profile claimed) world).run.2 = _ at history
  dsimp only at history
  change (run (comparisonProfiledVerifierStart queries setup.parent.profile claimed) world).run.2 =
    (if InputIndexedOracle.sha512 world input = setup.parent.profile ∧ InputIndexedOracle.sha512 world input = claimed then
      (some (comparisonBabyBearProfileParent queries (InputIndexedOracle.sha512 world input)),
        [NativeTranscript.Observation.hash input (List.ofFn (InputIndexedOracle.sha512 world input)),
          NativeTranscript.Observation.hash input (List.ofFn (InputIndexedOracle.sha512 world input))])
    else (none, [NativeTranscript.Observation.hash input (List.ofFn (InputIndexedOracle.sha512 world input))])).2 at history
  rw [published] at history
  rw [parent, history]
  by_cases same : claimed = setup.parent.profile
  · simp only [ite_eq_left same, true_and, ite_eq_left same.symm]
    rfl
  · simp only [same, Ne.symm same, and_false, ite_false]; rfl

open NativeTranscript (Observation) in
private theorem output_in_hashPrefix_iff (input : Input) (digest : List InputIndexedOracle.Byte)
    (count : ℕ) (tail : List Observation) (key : Input) (offset : ℕ) (raw : Input) :
    Observation.output key offset raw ∈ List.replicate count (Observation.hash input digest) ++ tail ↔
      Observation.output key offset raw ∈ tail := by
  simp only [List.mem_append]
  constructor
  · rintro (earlier | later)
    · have eq := List.eq_of_mem_replicate earlier
      cases eq
    · exact later
  · exact Or.inr

open NativeBabyBearLookupRegistry (ComparisonSchedule ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (Entries InputBytes EqualityKeyBudget compressionReadHeader reciprocalReadHeader) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearBoundScheduleProgram OpeningCoverage BatchCoverage) in
open ClosedByteMachineRootBudget (inputWork) in
/-- Charge the envelope's descriptor hashes to observations and input bytes.
The stage key budgets and accepting order extend to the complete verifier. -/
theorem comparisonProfiledScheduleVerifier_budgets (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (claimed : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule)
    (fields : ENNReal) (extra : ℕ) (world : World)
    (descriptorCap : (NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries)).length ≤ 2 ^ 64) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let profile := setup.parent.profile
    let input := NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries)
    let stage := babyBearBoundScheduleProgram 728 binding setup.parent construct
    (claimed = profile →
      (run stage world).run.2.length + 2 ≤ 2 ^ 64 ∧
      inputWork (run stage world).run.2 + 2 * input.length ≤ 2 ^ 132 ∧
      OpeningCoverage stage world profile fields 87 ∧ BatchCoverage stage world 141 ∧
      (LookupFactorKeyBudget stage world compressionReadHeader (2 ^ 23) ∧
        LookupFactorKeyBudget stage world reciprocalReadHeader (2 ^ 18)) ∧
      ScalarKeyBudget stage world (189 + extra) ∧
      ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget stage world n (15 + extra)) →
    let verify := comparisonProfiledScheduleVerifier queries setup claimed binding construct
    (Entries verify world (2 ^ 64) ∧ InputBytes verify world (2 ^ 132)) ∧
    OpeningCoverage verify world profile fields 87 ∧ BatchCoverage verify world 141 ∧
    (LookupFactorKeyBudget verify world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget verify world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget verify world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget verify world n (15 + extra) := by
  classical
  intro setup profile input stage covered verify
  let hash := NativeTranscript.Observation.hash input (List.ofFn profile)
  let Budget (program : Program (Option NativeTranscript.Transcript)) : Prop :=
    OpeningCoverage program world profile fields 87 ∧ BatchCoverage program world 141 ∧
    (LookupFactorKeyBudget program world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget program world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget program world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget program world n (15 + extra)
  have carry (program : Program (Option NativeTranscript.Transcript)) (count : ℕ)
      (runEq : (run verify world).run = ((run program world).run.1,
        List.replicate count hash ++ (run program world).run.2))
      (budget : Budget program) : Budget verify := by
    have read (input : Input) (offset : ℕ) (bytes : Input)
        (observed : NativeTranscript.Observation.output input offset bytes ∈ (run verify world).run.2) :
        NativeTranscript.Observation.output input offset bytes ∈ (run program world).run.2 := by
      rw [runEq] at observed
      exact (output_in_hashPrefix_iff _ _ count _ input offset bytes).mp observed
    have singleOrder : NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (List.replicate count hash) := by
      intro position input offset bytes quote found
      have present := List.mem_of_getElem? found
      have eq := List.eq_of_mem_replicate present
      dsimp only [hash] at eq
      cases eq
    have batchOrder : NativeBabyBearBatchIndexKey.FieldBeforeIndex (List.replicate count hash) := by
      intro position input offset bytes quote found
      have present := List.mem_of_getElem? found
      have eq := List.eq_of_mem_replicate present
      dsimp only [hash] at eq
      cases eq
    obtain ⟨⟨⟨fieldKeys, fieldSize, fieldReads⟩, ⟨singleKeys, singleSize, singleReads⟩, singleOrdered⟩,
      ⟨⟨batchKeys, batchSize, batchReads⟩, batchOrdered⟩,
      ⟨⟨cmpKeys, cmpSize, cmpReads⟩, ⟨recKeys, recSize, recReads⟩⟩,
      ⟨scalarKeys, scalarSize, scalarReads⟩, equality⟩ := budget
    refine ⟨⟨⟨fieldKeys, fieldSize, ?_⟩, ⟨singleKeys, singleSize, ?_⟩, ?_⟩,
      ⟨⟨batchKeys, batchSize, ?_⟩, ?_⟩, ⟨⟨cmpKeys, cmpSize, ?_⟩, ⟨recKeys, recSize, ?_⟩⟩,
      ⟨scalarKeys, scalarSize, ?_⟩, ?_⟩
    · exact fun request offset bytes parsed nonempty observed =>
        fieldReads request offset bytes parsed nonempty (read _ _ _ observed)
    · exact fun input quote offset bytes parsed nonempty observed =>
        singleReads input quote offset bytes parsed nonempty (read _ _ _ observed)
    · intro returned accepted
      rw [runEq] at accepted ⊢
      exact singleOrder.append (singleOrdered returned accepted)
    · exact fun input quote offset bytes parsed nonempty observed =>
        batchReads input quote offset bytes parsed nonempty (read _ _ _ observed)
    · intro returned accepted
      rw [runEq] at accepted ⊢
      exact batchOrder.append (batchOrdered returned accepted)
    · exact fun input offset bytes parsed nonempty observed =>
        cmpReads input offset bytes parsed nonempty (read _ _ _ observed)
    · exact fun input offset bytes parsed nonempty observed =>
        recReads input offset bytes parsed nonempty (read _ _ _ observed)
    · exact fun input offset bytes parsed nonempty observed =>
        scalarReads input offset bytes parsed nonempty (read _ _ _ observed)
    · intro n bound
      obtain ⟨keys, size, contains⟩ := equality n bound
      exact ⟨keys, size, fun input offset bytes header parsed nonempty observed =>
        contains input offset bytes header parsed nonempty (read _ _ _ observed)⟩
  have replay := comparisonProfiledScheduleVerifier_run queries key claimed binding construct world
  change (run verify world).run = (if claimed = profile then
    ((run stage world).run.1, [hash, hash] ++ (run stage world).run.2) else (none, [hash])) at replay
  change (Entries verify world (2 ^ 64) ∧ InputBytes verify world (2 ^ 132)) ∧ Budget verify
  by_cases claimEq : claimed = profile
  · have runEq := replay
    rw [ite_eq_left claimEq] at runEq
    obtain ⟨logCap, byteCap, budget⟩ := covered claimEq
    refine ⟨⟨?_, ?_⟩, carry stage 2 runEq budget⟩
    · change (run verify world).run.2.length ≤ _
      rw [runEq, List.length_append]
      exact (Nat.add_comm _ _).le.trans logCap
    · change inputWork (run verify world).run.2 ≤ _
      rw [runEq, ClosedByteMachineRootBudget.inputWork_append]
      change (input.length + (input.length + 0)) + inputWork (run stage world).run.2 ≤ _
      omega
  · let rejected : Program (Option NativeTranscript.Transcript) := .pure none
    have runEq := replay
    rw [ite_eq_right claimEq] at runEq
    have silent : Budget rejected := by
      refine ⟨⟨ClosedByteMachineBabyBearFieldWork.OpeningKeyBudget.pure _ _ _ _,
        NativeBabyBearSingleIndexCut.ColumnKeyBudget.pure _ _ _, ?_⟩,
        ⟨NativeBabyBearBatchIndexKey.KeyBudget.pure _ _ _, ?_⟩,
        ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩,
        (ScalarKeyBudget.pure _ world).weaken (Nat.zero_le _), ?_⟩
      · intro returned impossible
        cases impossible
      · intro returned impossible
        cases impossible
      · intro n _
        exact (EqualityKeyBudget.pure _ world n).weaken (Nat.zero_le _)
    refine ⟨⟨?_, ?_⟩, carry rejected 1 runEq silent⟩
    · change (run verify world).run.2.length ≤ _
      rw [runEq]
      change (1 : ℕ) ≤ 2 ^ 64
      decide
    · change inputWork (run verify world).run.2 ≤ _
      rw [runEq]
      change input.length + 0 ≤ _
      exact (by simpa only [Nat.add_zero] using descriptorCap : input.length + 0 ≤ 2 ^ 64).trans (by decide)

open NativeTranscript (Transcript) in
open NativeBabyBearLookupRegistry (ComparisonSchedule runVerifierStages) in
open NativeBabyBearLookupLogBudget (Entries SurroundingEntries ComparisonCompressionCoverage comparisonSchedule_entries_quota) in
open NativeBabyBearPbsExecution (LookupObservationLimits) in
/-- The native observation cap has room for both profile-envelope hashes. -/
theorem profiledSchedule_observations_withEnvelope_le (schedule : ComparisonSchedule) (start : Transcript) (world : World)
    (surrounding : SurroundingEntries) (extra : ℕ)
    (covered : ComparisonCompressionCoverage schedule start world surrounding extra)
    (surroundingCap : extra ≤ 2 ^ 60)
    (left : LookupObservationLimits schedule.leftHalf) (right : LookupObservationLimits schedule.rightHalf)
    (final : LookupObservationLimits schedule.finalLookup) :
    (run (runVerifierStages schedule.stages start) world).run.2.length + 2 ≤ 2 ^ 64 := by
  have leftCap := left.registered_le (covered.leftCap.trans (by decide : 4 ≤ 7))
  have rightCap := right.registered_le (covered.rightCap.trans (by decide : 4 ≤ 7))
  have finalCap := final.registered_le covered.finalCap
  have surroundingBound := covered.cap.trans surroundingCap
  have bounds : ∀ call ∈ [schedule.leftHalf, schedule.rightHalf, schedule.finalLookup],
      (∀ source ∈ call.registry.val, source.parameters.queries.val ≤ 2 ^ 16) ∧ call.helper.queries.val ≤ 2 ^ 16 := by
    intro call member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨left.sourceQueries, left.helperQueries⟩
    · exact ⟨right.sourceQueries, right.helperQueries⟩
    · exact ⟨final.sourceQueries, final.helperQueries⟩
  have count := comparisonSchedule_entries_quota schedule start world surrounding (2 ^ 16)
    covered.before covered.between covered.beforeFinal covered.afterFinal bounds
  unfold Entries at count
  omega

section

open NativePrefixCodec NativeGoldProfileWire
open InputIndexedOracle (Byte Input)

private theorem flatMap_length_le {A : Type} (encode : A → Input) (cap : ℕ)
    (bound : ∀ x, (encode x).length ≤ cap) (values : List A) :
    (values.flatMap encode).length ≤ values.length * cap := by
  induction values with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (bound x) ih).trans_eq (Nat.add_comm _ _)

private theorem vector_length_le {A : Type} (codec : Codec A) (cap : ℕ)
    (bound : ∀ x, (codec.encode x).length ≤ cap) (values : Vector A) :
    ((vector codec).encode values).length ≤ 9 + values.val.length * cap := by
  unfold vector
  rw [List.length_append]
  exact Nat.add_le_add (NativeUsizeMessage.encode_length _) (flatMap_length_le codec.encode cap bound _)

private theorem wide_length_le (value : Wide) : (wideCodec.encode value).length ≤ 17 := by
  change (wideEncode value).length ≤ _
  unfold wideEncode
  split
  · exact (NativeUsizeMessage.encode_length _).trans (by decide)
  · simp [TranscriptFrame.littleEndian_length]

private theorem byte_length_le (value : Byte) : (NativeByteCodec.byte.encode value).length ≤ 1 := by
  rfl

private theorem usize_length_le (v : NativeUsizeMessage.Usize) : (usize.encode v).length ≤ 9 :=
  NativeUsizeMessage.encode_length v

private theorem optional_usize_length_le (v : Option NativeUsizeMessage.Usize) :
    ((NativeGoldProfileWire.optional usize).encode v).length ≤ 10 := by
  cases v with
  | none => decide
  | some value =>
    change (NativeUsizeMessage.encode value).length + 1 ≤ 10
    exact Nat.add_le_add_right (NativeUsizeMessage.encode_length value) 1

private theorem role_length_le (r : ClassicalGoldDescriptor.RoleDescription) :
    (roleCodec.encode r).length ≤ 47 := by
  have h0 := usize_length_le r.numVariables
  have h1 := usize_length_le r.width
  have h2 := usize_length_le r.queries
  have h3 := optional_usize_length_le r.leftVariables
  have h4 := optional_usize_length_le r.blockWidth
  simp only [roleCodec, transport, Equiv.symm_symm, roleFields, Equiv.coe_fn_mk, product, List.length_append]
  omega

private theorem backend_length_le (backend : ClassicalGoldDescriptor.Backend) :
    (backendCodec.encode backend).length ≤ 1 := by
  cases backend <;> decide

private theorem specification_length_le (s : ClassicalGoldDescriptor.Specification) :
    (specificationCodec.encode s).length ≤ 208 := by
  have h0 := role_length_le (s.roles 0)
  have h1 := role_length_le (s.roles 1)
  have h2 := role_length_le (s.roles 2)
  have h3 := role_length_le (s.roles 3)
  have h4 := backend_length_le s.backend
  have h5 := usize_length_le s.blowup
  have h6 := optional_usize_length_le s.fragmentVariables
  simp only [specificationCodec, transport, Equiv.symm_symm, specificationFields, Equiv.coe_fn_mk,
    product, array_encode, List.length_append]
  omega

private theorem profile_length_le (profile : Profile) (prime basis merkle transcript : ℕ)
    (primeCap : profile.prime.val.length ≤ prime) (basisCap : profile.basisProducts.val.length ≤ basis)
    (merkleCap : profile.merkleSuite.val.length ≤ merkle) (transcriptCap : profile.transcriptSuite.val.length ≤ transcript) :
    (NativeGoldProfileParent.idInput profile).length ≤ 293 + prime + basis * 17 + merkle + transcript := by
  have version : (NativeGoldPbsSetupWire.bitsCodec.encode profile.version).length ≤ 9 :=
    NativeUsizeMessage.encode_length (NativeGoldPbsSetupWire.bitsWord profile.version)
  have spec := specification_length_le profile.specification
  have degree := usize_length_le profile.extensionDegree
  have primeBytes := (vector_length_le NativeByteCodec.byte 1 byte_length_le profile.prime).trans
    (Nat.add_le_add_left (by simpa using primeCap) _)
  have basisBytes := (vector_length_le wideCodec 17 wide_length_le profile.basisProducts).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right 17 basisCap) _)
  have merkleBytes := (vector_length_le NativeByteCodec.byte 1 byte_length_le profile.merkleSuite).trans
    (Nat.add_le_add_left (by simpa using merkleCap) _)
  have transcriptBytes := (vector_length_le NativeByteCodec.byte 1 byte_length_le profile.transcriptSuite).trans
    (Nat.add_le_add_left (by simpa using transcriptCap) _)
  have domain : (NativeTranscript.utf8 "HasteBoots classical profile v1").length ≤ 31 := by
    unfold NativeTranscript.utf8
    decide +kernel
  simp only [NativeGoldProfileParent.idInput, profileCodec, transport, Equiv.symm_symm, profileFields, Equiv.coe_fn_mk, product,
    NativeByteCodec.bytes, List.length_append]
  omega

/-- The descriptor byte bound holds for all four caller-supplied query counts. -/
theorem comparisonBabyBearProfile_idInput_length_le (queries : Fin 4 → Usize) :
    (NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries)).length ≤ 2 ^ 64 := by
  let profile := comparisonBabyBearProfile queries
  have prime : profile.prime.val.length ≤ 16 := by
    change NativeBabyBearColumnChecks.babyModulusBytes.val.length ≤ 16
    unfold NativeBabyBearColumnChecks.babyModulusBytes NativeTranscript.utf8
    decide +kernel
  have basis : profile.basisProducts.val.length ≤ 216 := by
    simp only [profile, comparisonBabyBearProfile, List.length_flatten, List.map_ofFn, Function.comp_apply,
      List.length_ofFn, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; decide
  have merkle : profile.merkleSuite.val.length ≤ 128 := by
    change NativeGoldProfileConstruction.merkleSuite.val.length ≤ 128
    unfold NativeGoldProfileConstruction.merkleSuite NativeTranscript.utf8
    decide +kernel
  have transcript : profile.transcriptSuite.val.length ≤ 128 := by
    change NativeGoldProfileConstruction.transcriptSuite.val.length ≤ 128
    unfold NativeGoldProfileConstruction.transcriptSuite NativeTranscript.utf8
    decide +kernel
  exact (profile_length_le profile 16 216 128 128 prime basis merkle transcript).trans (by decide)

end

open NativeBabyBearLookupRegistry (ComparisonSchedule ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (Entries InputBytes EqualityKeyBudget compressionReadHeader reciprocalReadHeader) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearBoundScheduleProgram OpeningCoverage BatchCoverage) in
/-- The concrete schedule's tighter byte bound leaves enough space for the
two descriptor hashes while retaining the original verifier byte cap. -/
theorem comparisonProfiledScheduleVerifier_budgets_ofTightBytes (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (claimed : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule)
    (fields : ENNReal) (extra : ℕ) (world : World) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let profile := setup.parent.profile
    let stage := babyBearBoundScheduleProgram 728 binding setup.parent construct
    (claimed = profile →
      (run stage world).run.2.length + 2 ≤ 2 ^ 64 ∧
      InputBytes stage world (12 * 2 ^ 128) ∧
      OpeningCoverage stage world profile fields 87 ∧ BatchCoverage stage world 141 ∧
      (LookupFactorKeyBudget stage world compressionReadHeader (2 ^ 23) ∧
        LookupFactorKeyBudget stage world reciprocalReadHeader (2 ^ 18)) ∧
      ScalarKeyBudget stage world (189 + extra) ∧
      ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget stage world n (15 + extra)) →
    let verify := comparisonProfiledScheduleVerifier queries setup claimed binding construct
    (Entries verify world (2 ^ 64) ∧ InputBytes verify world (2 ^ 132)) ∧
    OpeningCoverage verify world profile fields 87 ∧ BatchCoverage verify world 141 ∧
    (LookupFactorKeyBudget verify world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget verify world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget verify world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget verify world n (15 + extra) := by
  intro setup profile stage covered verify
  have descriptorCap := comparisonBabyBearProfile_idInput_length_le queries
  apply comparisonProfiledScheduleVerifier_budgets queries key claimed binding construct fields extra world descriptorCap
  intro matching
  obtain ⟨entries, bytes, keys⟩ := covered matching
  refine ⟨entries, ?_, keys⟩
  calc
    _ ≤ 12 * 2 ^ 128 + 2 * 2 ^ 64 := Nat.add_le_add bytes (Nat.mul_le_mul_left 2 descriptorCap)
    _ ≤ _ := by decide

open NativeTranscript (Transcript) in
open NativeBabyBearLookupRegistry (ComparisonSchedule runVerifierStages ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (InputBytes EqualityKeyBudget compressionReadHeader reciprocalReadHeader
  SurroundingEntries ComparisonCompressionCoverage comparisonSchedule_compression_key_budget_filtered
  comparisonSchedule_reciprocal_key_budget_filtered comparisonSchedule_scalar_key_budget_reached_filtered
  comparisonSchedule_equality_key_budget_reached_filtered) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearDecodeBoundCiphertexts babyBearBoundScheduleProgram
  OpeningCoverage BatchCoverage ComparisonRadixStreamBudgets) in
open NativeBabyBearPbsExecution (LookupObservationLimits) in
/-- Derive the schedule budgets with headroom for the profile envelope. -/
theorem profiledBoundSchedule_tight_budgets
    (binding : NativeBabyBearKeySwitchBinding.Binding) (start : Transcript)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule)
    (profile : Digest) (fields : ENNReal) (historyCaps streamCaps : SurroundingEntries)
    (historyExtra extra : ℕ) (historyLimit : historyExtra ≤ 2 ^ 60) (extraLimit : extra ≤ 2 ^ 16) (world : World)
    (covered : ∀ (decoded : BabyBearBoundCiphertexts 728 binding) (schedule : ComparisonSchedule),
        babyBearDecodeBoundCiphertexts 728 binding = some decoded →
        construct decoded = some schedule →
        let program := runVerifierStages schedule.stages start
        ComparisonCompressionCoverage schedule start world historyCaps historyExtra ∧
        LookupObservationLimits schedule.leftHalf ∧ LookupObservationLimits schedule.rightHalf ∧
        LookupObservationLimits schedule.finalLookup ∧
        InputBytes program world (12 * 2 ^ 128) ∧ OpeningCoverage program world profile fields 87 ∧
        BatchCoverage program world 141 ∧
        ComparisonRadixStreamBudgets schedule start world streamCaps extra) :
    let verify := babyBearBoundScheduleProgram 728 binding start construct
    ((run verify world).run.2.length + 2 ≤ 2 ^ 64 ∧ InputBytes verify world (12 * 2 ^ 128)) ∧
    OpeningCoverage verify world profile fields 87 ∧ BatchCoverage verify world 141 ∧
    (LookupFactorKeyBudget verify world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget verify world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget verify world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget verify world n (15 + extra) := by
  intro verify
  let Budget (program : Program (Option Transcript)) : Prop :=
    ((run program world).run.2.length + 2 ≤ 2 ^ 64 ∧ InputBytes program world (12 * 2 ^ 128)) ∧
    OpeningCoverage program world profile fields 87 ∧ BatchCoverage program world 141 ∧
    (LookupFactorKeyBudget program world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget program world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget program world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget program world n (15 + extra)
  change Budget verify
  have reject : Budget (.pure none) := by
    have entries : (run (.pure (none : Option Transcript)) world).run.2.length + 2 ≤ 2 ^ 64 := by
      change (2 : ℕ) ≤ 2 ^ 64
      decide
    refine ⟨⟨entries, Nat.zero_le _⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩, ?_, ?_⟩
    · exact ClosedByteMachineBabyBearFieldWork.OpeningKeyBudget.pure _ _ _ _
    · exact NativeBabyBearSingleIndexCut.ColumnKeyBudget.pure _ _ _
    · intro returned impossible
      cases impossible
    · exact NativeBabyBearBatchIndexKey.KeyBudget.pure _ _ _
    · intro returned impossible
      cases impossible
    · exact (ScalarKeyBudget.pure _ world).weaken (Nat.zero_le _)
    · intro n _
      exact (EqualityKeyBudget.pure _ world n).weaken (Nat.zero_le _)
  unfold verify babyBearBoundScheduleProgram
  cases decodedAt : babyBearDecodeBoundCiphertexts 728 binding with
  | none => exact reject
  | some decoded =>
    cases made : construct decoded with
    | none => rw [Option.bind_some, made]; exact reject
    | some schedule =>
      rw [Option.bind_some, made]
      obtain ⟨coverage, left, right, final, bytes, opening, batch, streams⟩ := covered decoded schedule decodedAt made
      have entries := profiledSchedule_observations_withEnvelope_le schedule start world historyCaps historyExtra coverage historyLimit left right final
      have compression := comparisonSchedule_compression_key_budget_filtered schedule start world
        streamCaps extra historyCaps historyExtra coverage streams.compression
      have reciprocal := comparisonSchedule_reciprocal_key_budget_filtered schedule start world
        streamCaps extra historyCaps historyExtra coverage streams.reciprocal
      have fuelLeft := left.lookupFuel
      have fuelRight := right.lookupFuel
      have fuelFinal := final.lookupFuel
      refine ⟨⟨entries, bytes⟩, opening, batch, ⟨compression.weaken ?_, reciprocal.weaken ?_⟩,
        comparisonSchedule_scalar_key_budget_reached_filtered schedule start world streamCaps extra historyCaps historyExtra
          coverage streams.scalar, ?_⟩
      · omega
      · omega
      · intro n dimension
        exact comparisonSchedule_equality_key_budget_reached_filtered schedule start world n
          streamCaps extra historyCaps historyExtra coverage (streams.equality n dimension)

open NativeBabyBearLookupRegistry (ComparisonSchedule runVerifierStages ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (Entries InputBytes EqualityKeyBudget compressionReadHeader reciprocalReadHeader
  SurroundingEntries ComparisonCompressionCoverage) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearDecodeBoundCiphertexts OpeningCoverage BatchCoverage
  ComparisonRadixStreamBudgets) in
open NativeBabyBearPbsExecution (LookupObservationLimits) in
/-- Transfer reached-stage coverage all the way through the profiled verifier. -/
theorem comparisonProfiledScheduleVerifier_budgets_ofReachedSchedule (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (claimed : Digest)
    (binding : NativeBabyBearKeySwitchBinding.Binding)
    (construct : BabyBearBoundCiphertexts 728 binding → Option ComparisonSchedule)
    (fields : ENNReal) (historyCaps streamCaps : SurroundingEntries)
    (historyExtra extra : ℕ) (historyLimit : historyExtra ≤ 2 ^ 60) (extraLimit : extra ≤ 2 ^ 16) (world : World) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    (∀ (decoded : BabyBearBoundCiphertexts 728 binding) (schedule : ComparisonSchedule),
        babyBearDecodeBoundCiphertexts 728 binding = some decoded →
        construct decoded = some schedule →
        let program := runVerifierStages schedule.stages setup.parent
        ComparisonCompressionCoverage schedule setup.parent world historyCaps historyExtra ∧
        LookupObservationLimits schedule.leftHalf ∧ LookupObservationLimits schedule.rightHalf ∧
        LookupObservationLimits schedule.finalLookup ∧
        InputBytes program world (12 * 2 ^ 128) ∧ OpeningCoverage program world setup.parent.profile fields 87 ∧
        BatchCoverage program world 141 ∧
        ComparisonRadixStreamBudgets schedule setup.parent world streamCaps extra) →
    let verify := comparisonProfiledScheduleVerifier queries setup claimed binding construct
    (Entries verify world (2 ^ 64) ∧ InputBytes verify world (2 ^ 132)) ∧
    OpeningCoverage verify world setup.parent.profile fields 87 ∧ BatchCoverage verify world 141 ∧
    (LookupFactorKeyBudget verify world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget verify world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget verify world (189 + extra) ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget verify world n (15 + extra) := by
  intro setup covered verify
  apply comparisonProfiledScheduleVerifier_budgets_ofTightBytes queries key claimed binding construct fields extra world
  intro _
  have paid := profiledBoundSchedule_tight_budgets binding setup.parent construct setup.parent.profile fields
    historyCaps streamCaps historyExtra extra historyLimit extraLimit world covered
  obtain ⟨⟨count, bytes⟩, budgets⟩ := paid
  exact ⟨count, bytes, budgets⟩

open NativeBabyBearLookupRegistry (ComparisonSchedule runVerifierStages) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearDecodeBoundCiphertexts
  babyBearBoundScheduleProgram babyBearBoundScheduleProgram_origin) in
/-- Acceptance of the joint run supplies the actual checked schedule and
its observation log after the published-profile envelope. -/
theorem comparisonProfiled_acceptedSchedule (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (construct : (setup : ComparisonProfiledSetup) → (state : State) →
      BabyBearBoundCiphertexts 728 (binding setup state) → Option ComparisonSchedule)
    (world : World) (returned : NativeTranscript.Transcript) :
    let verify := fun setup state => comparisonProfiledScheduleVerifier queries setup (claimed setup state)
      (binding setup state) (construct setup state)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let state := (run (take code (publicData setup) fuel (initialise code privateData)) world).run.1
    (run ambient world).run.1 = some returned →
    claimed setup state = setup.parent.profile ∧
    ∃ (decoded : BabyBearBoundCiphertexts 728 (binding setup state)) (schedule : ComparisonSchedule),
      babyBearDecodeBoundCiphertexts 728 (binding setup state) = some decoded ∧
      construct setup state decoded = some schedule ∧
      (run (runVerifierStages schedule.stages setup.parent) world).run.1 = some returned ∧
      (run (runVerifierStages schedule.stages setup.parent) world).run.2.Sublist (run ambient world).run.2 := by
  classical
  intro verify ambient setup state accepted
  let startup := (run (comparisonProfiledSetup queries key) world).run
  let attack := (run (take code (publicData setup) fuel (initialise code privateData)) world).run
  let obs := NativeTranscript.Observation.hash (NativeGoldProfileParent.idInput (comparisonBabyBearProfile queries))
    (List.ofFn setup.parent.profile)
  let stage := babyBearBoundScheduleProgram 728 (binding setup state) setup.parent (construct setup state)
  have execution :
      (run ambient world).run = ((run (verify setup state) world).run.1,
        startup.2 ++ (attack.2 ++ (run (verify setup state) world).run.2)) :=
    comparisonProfiledExperiment_run queries key code publicData privateData fuel verify world
  have envelope :
      (run (verify setup state) world).run =
        if claimed setup state = setup.parent.profile then
          ((run stage world).run.1, [obs, obs] ++ (run stage world).run.2)
        else (none, [obs]) :=
    comparisonProfiledScheduleVerifier_run queries key (claimed setup state) (binding setup state)
      (construct setup state) world
  rw [execution, envelope] at accepted
  by_cases same : claimed setup state = setup.parent.profile
  · rw [ite_eq_left same] at accepted
    obtain ⟨decoded, schedule, read, made, reached, trace⟩ :=
      babyBearBoundScheduleProgram_origin 728 (binding setup state) setup.parent returned
        (construct setup state) world accepted
    refine ⟨same, decoded, schedule, read, made, reached, ?_⟩
    rw [execution, envelope, ite_eq_left same]
    change List.Sublist _ (startup.2 ++ (attack.2 ++ ([obs, obs] ++ (run stage world).run.2)))
    change (run stage world).run.2 = _ at trace
    rw [trace]
    exact (List.sublist_append_right _ _).trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
  · rw [ite_eq_right same] at accepted
    cases accepted

open NativeTranscript (utf8) in
theorem comparisonBabyBearProfileParent_framed (queries : Fin 4 → Usize) (digest : Digest) :
    NativeTranscriptFraming.Framed (comparisonBabyBearProfileParent queries digest) := by
  unfold comparisonBabyBearProfileParent NativeGoldProfileParent.atomicColumns NativeGoldProfileParent.atomicZero
    NativeGoldProfileParent.atomicPhases NativeGoldProfileParent.atomicNtt NativeTranscript.appendBytes
  apply NativeTranscriptFraming.absorb
  · apply NativeTranscriptFraming.absorb
    · apply NativeTranscriptFraming.absorb
      · apply NativeTranscriptFraming.absorb
        · apply NativeTranscriptFraming.absorb
          · apply NativeTranscriptFraming.absorb
            · exact NativeTranscriptFraming.new _ _ (by decide +kernel)
            · constructor
              · change (utf8 "typed prime field").length < TranscriptFrame.lengthLimit
                decide +kernel
              · change (TranscriptFrame.littleEndian 16 babyBearModulus).length < TranscriptFrame.lengthLimit
                rw [TranscriptFrame.littleEndian_length]
                decide
          · unfold TranscriptFrame.Valid; decide +kernel
        · unfold TranscriptFrame.Valid; decide +kernel
      · unfold TranscriptFrame.Valid; decide +kernel
    · unfold TranscriptFrame.Valid; decide +kernel
  · constructor
    · change (utf8 "classical trusted profile").length < TranscriptFrame.lengthLimit
      decide +kernel
    · change (NativeGoldProfileWire.profileCodec.encode (comparisonBabyBearProfile queries)).length < _
      have cap := comparisonBabyBearProfile_idInput_length_le queries
      rw [NativeGoldProfileParent.idInput, List.length_append] at cap
      have positive : 0 < (utf8 "HasteBoots classical profile v1").length := by decide +kernel
      change _ < 2 ^ 64
      omega

open NativeBabyBearLookupRegistry (VerifierStage) in
open NativeBabyBearRadixProgram (radixParentAfter radixParentAfter_preserves) in
/-- Radix checks start from the profile published in the same oracle world.
An accepted prefix can extend its framing while retaining that profile. -/
theorem comparisonProfiled_radixParent_valid (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (earlier : World → List VerifierStage)
    (world : World)
    (preserve : ∀ stage ∈ earlier world, ∀ input output,
      NativeTranscriptFraming.Framed input →
      (run (stage.runFrom input) world).run.1 = some output →
      NativeTranscriptFraming.Framed output ∧ output.profile = input.profile) :
    let start := fun w => (run (comparisonProfiledSetup queries key) w).run.1.parent
    NativeTranscriptFraming.Framed (radixParentAfter earlier start world) ∧
      (radixParentAfter earlier start world).profile = (start world).profile := by
  intro start
  apply radixParentAfter_preserves earlier start
    (fun parent => NativeTranscriptFraming.Framed parent ∧ parent.profile = (start world).profile) world
  · refine ⟨?_, rfl⟩
    change NativeTranscriptFraming.Framed (run (comparisonProfiledSetup queries key) world).run.1.parent
    rw [comparisonProfiledSetup_run]
    exact comparisonBabyBearProfileParent_framed queries _
  · intro stage member input valid output accepted
    obtain ⟨framed, profile⟩ := preserve stage member input output valid.1 accepted
    exact ⟨framed, profile.trans valid.2⟩

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
open NativeBabyBearRadixProgram (radixParentAfter) in
/-- Restrict a pointwise classifier's prefix to the world it classifies.
Every other world gets the empty prefix and the same fixed initial parent. -/
theorem comparisonProfiled_fixedRadixPrefix (earlier : World → List VerifierStage)
    (start : World → NativeTranscript.Transcript) (world : World)
    (initial : NativeTranscriptFraming.Framed (start world))
    (valid : NativeTranscriptFraming.Framed (radixParentAfter earlier start world) ∧
      (radixParentAfter earlier start world).profile = (start world).profile) :
    ∃ fixedEarlier : World → List VerifierStage,
      fixedEarlier world = earlier world ∧
      radixParentAfter fixedEarlier (fun _ => start world) world = radixParentAfter earlier start world ∧
      ∀ w, NativeTranscriptFraming.Framed (radixParentAfter fixedEarlier (fun _ => start world) w) ∧
        (radixParentAfter fixedEarlier (fun _ => start world) w).profile = (start world).profile := by
  classical
  let fixedEarlier := fun w => if w = world then earlier world else []
  have same : fixedEarlier world = earlier world := ite_eq_left rfl
  have parentEq : radixParentAfter fixedEarlier (fun _ => start world) world =
      radixParentAfter earlier start world := by
    simp only [radixParentAfter, same]
  refine ⟨fixedEarlier, same, parentEq, ?_⟩
  intro w
  by_cases equal : w = world
  · subst w
    rw [parentEq]
    exact valid
  · have empty : fixedEarlier w = [] := ite_eq_right equal
    have parent : radixParentAfter fixedEarlier (fun _ => start world) w = start world := by
      simp only [radixParentAfter, empty, runVerifierStages, OracleProgram.run,
        CanonicalTranscriptSampler.run_pure, Option.getD_some]
    rw [parent]
    exact ⟨initial, rfl⟩

open NativeBabyBearLookupRegistry (ComparisonSchedule VerifierStage ScalarHealingGood ScalarHealingGeometry runVerifierStages) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionCoverage SurroundingEntries) in
open NativeBabyBearLinearRisk (linearReferenceSources) in
open NativeBabyBearRadixProgram (BabyBearScheduledRadixPair comparisonRequests RadixLinearContext
  radixParentAfter canonicalRadixDigitCount_five finalMaskMessages SharedOpeningFailure
  ComparisonAlgebraFailure FinalMaskWrongDigit BabyBearExtractionArithmeticFailure) in
/-- Classify an accepted final-mask arithmetic failure using the setup profile
of the reached world and the linear check charged by the profiled bound. -/
theorem comparisonProfiled_classifyFinalMaskArithmetic {A : Type} (ambient : Program A) (world : World)
    (dummy : Digest) (schedule : ComparisonSchedule)
    (pair : BabyBearScheduledRadixPair 5 (by decide))
    (flatFits : (NativeBabyBearLookupChild.multiplicities
      (comparisonRequests 5 (Or.inl rfl) (by decide) pair.length 1 pair.multiplicities)).length < 2 ^ 64)
    (layout : FinalMaskScheduleLayout schedule pair flatFits)
    (length : pair.length = ⟨2048, by decide⟩)
    (earlier : World → List VerifierStage) (start : World → NativeTranscript.Transcript)
    (masks : World → Fin 1024 → BabyBear) (settings : World → NativeBabyBearColumnChecks.BatchParameters)
    (roots : World → NativeRootMessage.Digest) (digits borrows : World → List NativeRootMessage.Digest)
    (prefixEq : earlier world = layout.earlier) (primary : roots world = pair.input)
    (parameters : settings world = pair.parameters) (digitRoots : digits world = pair.digits)
    (borrowRoots : borrows world = pair.borrows)
    (initial : NativeTranscriptFraming.Framed (start world))
    (parents : ∀ w, NativeTranscriptFraming.Framed (radixParentAfter earlier start w) ∧
      (radixParentAfter earlier start w).profile = (start w).profile)
    (cap : ℕ) (fuelFits : pair.fieldFuel ≤ cap)
    (geometry : ScalarHealingGeometry (withCalibratedComparisonFuel pair.comparison).params)
    (source : geometry.source = .finalSource) (helper : geometry.helper = .finalHelper)
    {chargedParams : NativeBabyBearLookupChild.Parameters}
    (charged : ScalarHealingGeometry chargedParams)
    (chargedSource : charged.source = .finalSource) (chargedHelper : charged.helper = .finalHelper)
    (chargedLookup : schedule.finalLookup.params = chargedParams)
    (returned : NativeTranscript.Transcript)
    (accepted : (run (runVerifierStages schedule.stages (start world)) world).run.1 = some returned)
    (included : (run (runVerifierStages schedule.stages (start world)) world).run.2.Sublist (run ambient world).run.2)
    (good : ScalarHealingGood ambient world dummy)
    (agrees : linearReferenceSources ambient world .finalSource (Or.inr rfl) dummy (fun _ : Unit =>
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (settings world)), roots world)) () =
        SubclaimSourceLayout.source (front := 4) (suffix := 4) (finalMaskMessages (masks world)))
    {surrounding : SurroundingEntries} {extra : ℕ}
    (covered : ComparisonCompressionCoverage schedule (start world) world surrounding extra)
    (arithmetic : FinalMaskWrongDigit ambient world dummy (masks world) pair.parameters pair.digits pair.borrows
      geometry source ∨ SharedOpeningFailure ambient world (start world).profile dummy ∨
        world ∈ BabyBearExtractionArithmeticFailure ambient dummy 728)
    (noExtraction : world ∉ BabyBearExtractionArithmeticFailure ambient dummy 728) :
    SharedOpeningFailure ambient world (start world).profile dummy ∨
      (∃ position, (ProfiledRadixLinearContext.ofRadix (fun w => (start w).profile) cap
        .finalSource (Or.inr rfl) 5 (by decide) (by rw [canonicalRadixDigitCount_five])
        (radixParentAfter earlier start) settings roots digits borrows
        (fun w => (parents w).1) (fun w => (parents w).2)).StopAt ambient world dummy position) ∨
      ComparisonAlgebraFailure ambient world charged dummy := by
  obtain ⟨fixedEarlier, fixedPrefix, fixedParent, fixedParents⟩ :=
    comparisonProfiled_fixedRadixPrefix earlier start world initial (parents world)
  let fixed := RadixLinearContext.ofRadix (start world).profile pair.fieldFuel .finalSource (Or.inr rfl)
    5 (by decide) (by rw [canonicalRadixDigitCount_five])
    (radixParentAfter fixedEarlier (fun _ => start world)) settings roots digits borrows
    (fun w => (fixedParents w).1) (fun w => (fixedParents w).2)
  have classified := FinalMaskScheduleLayout.classifyArithmetic ambient world dummy (start world).profile
    schedule pair flatFits layout length fixedEarlier (fun _ => start world) masks settings roots digits borrows
    (fixedPrefix.trans prefixEq) primary parameters digitRoots borrowRoots (fun _ => ⟨initial, rfl⟩)
    fixedParents (fun _ => fixed) rfl geometry source helper charged chargedSource chargedHelper chargedLookup
    returned accepted included good agrees covered arithmetic noExtraction
  rcases classified with opening | ⟨_, position, stopped⟩ | algebra
  · exact Or.inl opening
  · refine Or.inr (Or.inl ⟨position, ?_⟩)
    exact ProfiledRadixLinearContext.stopAt_ofRadix_of_fixed ambient world dummy position pair.fieldFuel cap
      fuelFits .finalSource (Or.inr rfl) 5 (by decide) (by rw [canonicalRadixDigitCount_five])
      _ _ settings settings roots roots digits digits borrows borrows _ _ _ _
      fixedParent rfl rfl rfl rfl stopped
  · exact Or.inr (Or.inr algebra)

open NativeBabyBearLookupRegistry (VerifierStage ComparisonScalarSizes ScalarHealingGeometry ScalarHealingGood runVerifierStages) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionCoverage SurroundingEntries) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeBabyBearLinearRisk (linearReferenceSources) in
open NativeBabyBearRadixProgram (radixLayoutAt radixLayoutKeys canonicalRadixDigitCount_eight radixCellAddress
  radixParentAfter SharedOpeningFailure ComparisonAlgebraFailure) in
/-- Either blind radix check can charge its stopping witness to the profiled
linear check when its reached packet matches the profiled inputs. -/
theorem comparisonProfiled_classifyBlindRadixDigit {A : Type}
    (selected : CalibratedMonomialScheduleInput) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (ambient : Program A) (world : World) (dummy : NativeRootMessage.Digest) (source : Bool)
    (start : World → NativeTranscript.Transcript) (returned : NativeTranscript.Transcript)
    (earlier : World → List VerifierStage)
    (prefixEq : earlier world = selected.blindRadixPrefix binding source)
    (parents : ∀ w, NativeTranscriptFraming.Framed (radixParentAfter earlier start w) ∧
      (radixParentAfter earlier start w).profile = (start w).profile)
    (settings : World → BatchParameters) (roots : World → Digest) (digits borrows : World → List Digest)
    (cap : ℕ)
    {surrounding : SurroundingEntries} {extra : ℕ}
    (coverage : ComparisonCompressionCoverage (selected.schedule binding) (start world) world surrounding extra)
    (accepted : (run (runVerifierStages (selected.schedule binding).stages (start world)) world).run.1 = some returned)
    (included : (run (runVerifierStages (selected.schedule binding).stages (start world)) world).run.2.Sublist
      (run ambient world).run.2)
    (good : ScalarHealingGood ambient world dummy)
    (cell : MatrixFold.Cube (NativeBrakedownCalibration.left .babyBear .source +
      (NativeBrakedownCalibration.roleVariables .babyBear .source - NativeBrakedownCalibration.left .babyBear .source)))
    (lane : Fin 8)
    (digit : Fin (canonicalRadixDigitCount 8 (by decide))) :
    let pair := if source then selected.right else selected.left
    pair.fieldFuel ≤ cap →
    pair.parameters = settings world → pair.input = roots world →
    pair.digits = digits world → pair.borrows = borrows world →
    ∀ (sizes : ComparisonScalarSizes (withCalibratedComparisonFuel pair.comparison) .helper .source),
    let geometry : ScalarHealingGeometry (withCalibratedComparisonFuel pair.comparison).params :=
      ⟨.source, .helper, Or.inl rfl, Or.inl rfl, sizes.source, sizes.helper⟩
    let layout := radixLayoutAt pair.parameters 8 (by decide) pair.input pair.digits pair.borrows world
    let small : canonicalRadixDigitCount 8 (by decide) ≤ 7 := by rw [canonicalRadixDigitCount_eight]; decide
    let tables := linearReferenceSources ambient world .source (Or.inl rfl) dummy (radixLayoutKeys layout small)
    (radixCellAddress geometry cell lane).val < pair.length.val →
    (tables (DecompositionLinear.digit digit) cell lane).val ≠
      (tables DecompositionLinear.input cell lane).val / (2 ^ 8) ^ digit.val % (2 ^ 8) →
    SharedOpeningFailure ambient world (start world).profile dummy ∨
      (∃ position, (ProfiledRadixLinearContext.ofRadix (fun w => (start w).profile) cap
        .source (Or.inl rfl) 8 (by decide) (by rw [canonicalRadixDigitCount_eight]; decide)
        (radixParentAfter earlier start) settings roots digits borrows
        (fun w => (parents w).1) (fun w => (parents w).2)).StopAt ambient world dummy position) ∨
      ComparisonAlgebraFailure ambient world geometry dummy := by
  intro pair fuelFits settingsEq rootsEq digitsEq borrowsEq sizes geometry layout small tables active wrong
  have reachedParent (parent : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (selected.blindRadixPrefix binding source) (start world)) world).run.1 =
        some parent) : radixParentAfter earlier start world = parent := by
    simp only [radixParentAfter, prefixEq, reached, Option.getD_some]
  have valid (parent : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (selected.blindRadixPrefix binding source) (start world)) world).run.1 =
        some parent) : NativeTranscriptFraming.Framed parent ∧ parent.profile = (start world).profile :=
    reachedParent parent reached ▸ parents world
  have classified := selected.classifyBlindRadixDigit binding ambient world dummy source
    (start world) returned coverage accepted included good valid cell lane digit sizes active wrong
  rcases classified with opening | ⟨parent, reached, position, stopped⟩ | algebra
  · exact Or.inl opening
  · refine Or.inr (Or.inl ⟨position, ?_⟩)
    obtain ⟨framed, trusted⟩ := valid parent reached
    exact ProfiledRadixLinearContext.stopAt_ofRadix_of_fixed ambient world dummy position pair.fieldFuel cap
      fuelFits .source (Or.inl rfl) 8 (by decide) small
      (radixParentAfter earlier start) (fun _ => parent)
      settings (fun _ => pair.parameters) roots (fun _ => pair.input)
      digits (fun _ => pair.digits) borrows (fun _ => pair.borrows)
      (fun w => (parents w).1) (fun w => (parents w).2) (fun _ => framed) (fun _ => trusted)
      (reachedParent parent reached).symm settingsEq rootsEq digitsEq borrowsEq stopped
  · exact Or.inr (Or.inr algebra)

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
open NativeBabyBearLookupLogBudget (Entries) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening) in
/-- Checked packets provide the lookup and surrounding-stage coverage used
by the profiled verifier's observation budgets. -/
theorem comparisonProfiled_checkedStageCoverage
    (binding : NativeBabyBearKeySwitchBinding.Binding) (initialReady : Bool)
    (initialBytes fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (checked : checkComparisonBoundRoots binding initialReady initialBytes fieldFuel openingFuel
      accumulator monomialAt extraction candidate true = some (original, opening))
    (accEq : original.beforeMonomial = [accumulator.stage original.fieldFuel original.openingFuel])
    (monoEq : original.monomialProduct = [(monomialAt original.openingFuel).stage original.monomial])
    (postEq : original.keySwitchAfterProduct = [])
    (afterEq : (original.schedule binding).afterFinal = [extraction.checkedStage binding])
    (start : NativeTranscript.Transcript) (world : World) (initial : NativeTranscriptFraming.Framed start) :
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    ComparisonStageCoverage (selected.schedule binding) start world ⟨2 ^ 45, 2 ^ 33, 2 ^ 45, 2 ^ 39⟩ (2 ^ 47) ∧
      (∀ stage ∈ (selected.schedule binding).beforeFinal, ∀ input output,
        NativeTranscriptFraming.Framed input →
        (run (stage.runFrom input) world).run.1 = some output → NativeTranscriptFraming.Framed output) := by
  obtain ⟨_, _, _, bindingFits, responseFits, _, fuelFits, packetFits, sourceFits, lookupLimits, nttFits, accFits, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) checked
  let selected := original.withKnownInput mask opening fieldFuel openingFuel
  have guarded := (checkComparisonBoundRoots_guard checked).2 rfl
  have fieldCap : selected.fieldFuel ≤ 2 ^ 20 := fuelFits.1
  have openingCap : selected.openingFuel ≤ 2 ^ 20 := fuelFits.2.1
  have hadamardColumns : ∀ slot, (selected.hadamard.openings slot).columns.length ≤ 2 ^ 32 := by
    unfold ComparisonArithmeticPacketFits at packetFits
    tauto
  have blindColumns : ∀ slot side, ((selected.blind slot).openings side).columns.length ≤ 2 ^ 32 := by
    unfold ComparisonArithmeticPacketFits at packetFits
    tauto
  let schedule := selected.schedule binding
  let bindingStage := NativeBabyBearRadixProgram.babyBearKeySwitchBindingStage binding
  let monomialNtt := NativeBabyBearRadixProgram.babyBearMonomialNttStage selected.fieldFuel selected.openingFuel
    selected.monomial
  let nttStage := NativeBabyBearRadixProgram.babyBearKeySwitchNttStage binding
    selected.fieldFuel selected.openingFuel selected.calls
  let productStage := NativeBabyBearRadixProgram.babyBearKeySwitchProductStage binding
    selected.productFuel selected.openingFuel (NativeBabyBearRadixProgram.babyBearKeySwitchProductEvaluations
      selected.calls) selected.product
  let arithmetic := selected.beforeMonomial ++ [monomialNtt] ++ selected.monomialProduct ++ [bindingStage]
  let suffix := selected.keySwitchInput ++ [nttStage, productStage]
  let linear := ((calibrateRadixPair selected.final).components (Or.inl rfl) selected.finalFits .finalSource).1
  have order : schedule.beforeFinal = arithmetic ++ suffix ++ [linear] := by
    have post : selected.keySwitchAfterProduct = [] := postEq
    simp only [schedule, arithmetic, suffix, linear, bindingStage, monomialNtt, nttStage, productStage,
      CalibratedMonomialScheduleInput.schedule, calibratedMonomialComparisonSchedule,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithMonomialNtt,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithHadamardAndKeySwitchProduct,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithKeySwitchProduct,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithKeySwitchNtt,
      NativeBabyBearRadixProgram.pbsComparisonSchedule, post, List.append_assoc]
    rfl
  have tail : (selected.finalMaskLayout binding).earlier.drop
      (selected.knownInputPrefix binding).length = suffix := by
    have split := calibratedMonomialComparisonSchedule_bindingSplit selected.left selected.right selected.final
      selected.leftFits selected.rightFits selected.finalFits selected.beforeMonomial selected.monomialProduct
      selected.keySwitchInput selected.keySwitchAfterProduct selected.extraction binding
      selected.fieldFuel selected.openingFuel selected.productFuel selected.blind selected.monomial selected.hadamard
      selected.calls selected.product
    change (selected.finalMaskLayout binding).earlier = _ at split
    have post : selected.keySwitchAfterProduct = [] := postEq
    rw [post, List.append_nil] at split
    have joined : (selected.finalMaskLayout binding).earlier =
        selected.knownInputPrefix binding ++ suffix := by
      simpa only [CalibratedMonomialScheduleInput.knownInputPrefix, CalibratedMonomialScheduleInput.schedule,
        post, suffix, nttStage, productStage,
        List.append_assoc, List.cons_append, List.nil_append] using split
    rw [joined, List.drop_left]
  have preserveFinal (stage : NativeBabyBearLookupRegistry.VerifierStage)
      (member : stage ∈ schedule.beforeFinal) (input : NativeTranscript.Transcript)
      (framed : NativeTranscriptFraming.Framed input) (output : NativeTranscript.Transcript)
      (accepted : (run (stage.runFrom input) world).run.1 = some output) :
      NativeTranscriptFraming.Framed output := by
    rw [order] at member
    rcases List.mem_append.mp member with prior | last
    · rcases List.mem_append.mp prior with ordinary | late
      · exact (selected.knownInputArithmeticStages_preserves binding world accumulator
          (monomialAt original.openingFuel) extraction opening accEq monoEq
          packetFits responseFits sourceFits accFits nttFits bindingFits stage
          (by
            simpa only [CalibratedMonomialScheduleInput.knownInputArithmeticStages, arithmetic, List.append_assoc] using
              List.mem_append_right (schedule.before ++ schedule.between) ordinary)
          input output framed accepted).1
      · exact NativeTranscriptFraming.of_extension framed
          (original.finalMaskSuffix_extends binding mask
            opening fieldFuel openingFuel world responseFits.1 responseFits.2.1
            (fun slot => (nttFits.2.1 slot).keySwitchChecked) postEq stage (tail.symm ▸ late)
            input output accepted).extends
    · obtain rfl := List.mem_singleton.mp last
      exact (comparisonRadix_preserves selected.final (Or.inl rfl) .finalSource selected.finalFits packetFits.2.2.1.count
        responseFits.2.2.2.2.2.1 input output world framed accepted).1
  have remaining := guarded.2.2.lookupCoverage (schedule := schedule) lookupLimits lookupLimits.prepareFrames guarded.2.1 guarded.1
    initial
    (fun stage member input framed output accepted =>
      (selected.knownInputArithmeticStages_preserves binding world accumulator
        (monomialAt original.openingFuel) extraction opening accEq monoEq
        packetFits responseFits sourceFits accFits nttFits bindingFits stage
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))))
        input output framed accepted).1)
    preserveFinal ⟨sourceFits.1, sourceFits.2.1, sourceFits.2.2.1⟩
  have finalPrefix (parent : NativeTranscript.Transcript) :=
    CalibratedMonomialScheduleInput.beforeFinal_entries original binding mask
      opening fieldFuel openingFuel accumulator
      (monomialAt original.openingFuel) extraction accEq monoEq postEq
      fuelFits packetFits parent world
  refine ⟨⟨remaining, by decide, finalPrefix,
    fun parent => CalibratedMonomialScheduleInput.before_entries selected binding
      packetFits.1 fieldCap openingCap hadamardColumns blindColumns parent world,
    fun parent => CalibratedMonomialScheduleInput.between_entries selected binding
      packetFits.2.1 parent world, ?_⟩,
    fun stage member input output framed accepted => preserveFinal stage member input framed output accepted⟩
  intro parent
  have after : (selected.schedule binding).afterFinal =
      [extraction.checkedStage binding] :=
    afterEq
  have zero : extraction.zeroFuel ≤ 2 ^ 20 := by
    unfold ComparisonArithmeticFuelFits at fuelFits
    tauto
  have openingFuel : extraction.openingFuel ≤ 2 ^ 20 := by
    unfold ComparisonArithmeticFuelFits at fuelFits
    tauto
  have columns : extraction.columns.length ≤ 2 ^ 32 := by
    unfold ComparisonArithmeticPacketFits at packetFits
    tauto
  change NativeBabyBearLookupLogBudget.Entries (runVerifierStages (selected.schedule binding).afterFinal parent)
    world (2 ^ 39)
  rw [after]
  exact extraction.checkedStage_entries_le binding parent world zero openingFuel columns

open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening) in
/-- Install the arithmetic stages from the checked public inputs before
checking the packet's commitment roots. -/
noncomputable def comparisonProfiled_checkedPacket
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey) (start : NativeTranscript.Transcript)
    (fieldFuel openingFuel : ℕ) {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources) (monomialAt : ℕ → BabyBearMonomialProductStageInput)
    (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening)) :
    Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening) :=
  checkComparisonBoundRoots binding true start.input.length fieldFuel openingFuel accumulator monomialAt extraction
    (checkComparisonAccumulatorRoots accumulator.roots
      (checkComparisonPublicKey key binding.key ((checkComparisonBlindKey blindKey candidate).map fun (packet, opening) =>
        ({ packet with
          beforeMonomial := [accumulator.stage packet.fieldFuel packet.openingFuel]
          monomialProduct := [(monomialAt packet.openingFuel).stage packet.monomial]
          keySwitchAfterProduct := []
          extraction := [extraction.checkedStage binding] }, opening)))) true

open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening) in
theorem comparisonProfiled_checkedPacket_installedStages
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey) (start : NativeTranscript.Transcript)
    (fieldFuel openingFuel : ℕ) {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources) (monomialAt : ℕ → BabyBearMonomialProductStageInput)
    (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (packet : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (selected : comparisonProfiled_checkedPacket binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (packet, opening)) :
    packet.beforeMonomial = [accumulator.stage packet.fieldFuel packet.openingFuel] ∧
    packet.monomialProduct = [(monomialAt packet.openingFuel).stage packet.monomial] ∧
    packet.keySwitchAfterProduct = [] ∧
    (packet.schedule binding).afterFinal = [extraction.checkedStage binding] ∧
    blindKey.roots.val = List.ofFn (fun slot => (packet.hadamard.keys slot).root) := by
  unfold comparisonProfiled_checkedPacket at selected
  have checked := (checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (packet, opening) selected).1
  have guarded := checkComparisonAccumulatorRoots_some accumulator.roots _ (packet, opening) checked
  have keyBound := checkComparisonPublicKey_eq _ _ _ _ guarded.1
  have proof := guarded.1
  unfold checkComparisonPublicKey at proof
  rw [ite_eq_left keyBound] at proof
  obtain ⟨⟨raw, rawOpening⟩, blindChecked, boundPacket⟩ := Option.map_eq_some_iff.mp proof
  have blindRoots := checkComparisonBlindKey_some blindKey _ (raw, rawOpening) blindChecked
  have packetEq : { raw with
      beforeMonomial := [accumulator.stage raw.fieldFuel raw.openingFuel]
      monomialProduct := [(monomialAt raw.openingFuel).stage raw.monomial]
      keySwitchAfterProduct := []
      extraction := [extraction.checkedStage binding] } = packet :=
    congrArg Prod.fst boundPacket
  rw [← packetEq]
  exact ⟨rfl, rfl, rfl, rfl, blindRoots⟩

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionCoverage InputBytes) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening OpeningCoverage BatchCoverage) in
open NativeBabyBearPbsExecution (LookupObservationLimits) in
open ClosedByteMachineBabyBearFieldWork (roleRate) in
/-- The checked packet pays for compression, openings, and bytes under
the actual starting transcript and its profile. -/
theorem comparisonProfiled_checkedScheduleBudgets
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (start : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (selectedPacket : comparisonProfiled_checkedPacket binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening))
    (world : World) (initial : NativeTranscriptFraming.Framed start) :
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let schedule := selected.schedule binding
    let program := runVerifierStages schedule.stages start
    let fields := (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) +
      (114 * roleRate .source + 66 * roleRate .finalSource)
    ComparisonCompressionCoverage schedule start world ⟨2 ^ 45, 2 ^ 33, 2 ^ 45, 2 ^ 39⟩ (2 ^ 47) ∧
      LookupObservationLimits schedule.leftHalf ∧ LookupObservationLimits schedule.rightHalf ∧
      LookupObservationLimits schedule.finalLookup ∧
      InputBytes program world (12 * 2 ^ 128) ∧ OpeningCoverage program world start.profile fields 87 ∧
      BatchCoverage program world 141 := by
  intro selected schedule program fields
  obtain ⟨accEq, monoEq, postEq, afterEq, _⟩ :=
    comparisonProfiled_checkedPacket_installedStages binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate original opening selectedPacket
  unfold comparisonProfiled_checkedPacket at selectedPacket
  have ⟨frames, _⟩ := comparisonProfiled_checkedStageCoverage binding true start.input.length fieldFuel openingFuel
    mask accumulator monomialAt extraction _ original opening selectedPacket accEq monoEq postEq afterEq
    start world initial
  obtain ⟨_, _, _, bindingFits, responseFits, parentCap, fuelFits, packetFits, sourceFits, lookupLimits, nttFits, accFits, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) selectedPacket
  have calibrated := checkComparisonBoundRoots_maskCalibrated _ _ _ _ _ _ _ _ _ (original, opening) selectedPacket
  have arithmetic := original.arithmeticOpeningCoverage binding mask opening fieldFuel
    openingFuel accumulator (monomialAt original.openingFuel) extraction world start.profile
    accEq monoEq postEq afterEq packetFits responseFits sourceFits accFits nttFits calibrated bindingFits
  have covered := frames.openingBatchCoverage initial rfl arithmetic
  have caps := original.openingCaps binding mask opening fieldFuel openingFuel
    accumulator (monomialAt original.openingFuel) extraction accEq monoEq postEq afterEq lookupLimits
  have bytes := selectedComparisonTightInputBytes original binding mask opening fieldFuel openingFuel start world parentCap
    accumulator (monomialAt original.openingFuel) extraction accEq monoEq postEq afterEq packetFits fuelFits
    responseFits bindingFits sourceFits lookupLimits nttFits accFits.checked
  obtain ⟨⟨fieldKeys, fieldSize, fieldReads⟩, ⟨singleKeys, singleSize, singleReads⟩, singleOrder⟩ := covered.1
  obtain ⟨⟨batchKeys, batchSize, batchReads⟩, batchOrder⟩ := covered.2.1
  obtain ⟨left, right, final⟩ := selected.observationLimits binding
  exact ⟨selected.compressionCoverage binding start world _ _ frames, left, right, final, bytes,
    ⟨⟨fieldKeys, fieldSize.trans caps.1, fieldReads⟩, ⟨singleKeys, singleSize.trans caps.2.2, singleReads⟩, singleOrder⟩,
    ⟨⟨batchKeys, batchSize.trans caps.2.1, batchReads⟩, batchOrder⟩⟩

open NativeBabyBearLookupRegistry (runVerifierStages) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening
  ComparisonStreamKeyExclusions ComparisonRadixStreamBudgets radixParentAfter radixParentAfter_preserves
  babyBearKeySwitchKnownInputBindingStage babyBearKeySwitchKnownInputOpeningStage babyBearKeySwitchKnownInputWords) in
set_option maxHeartbeats 1200000 in
/-- The checked surrounding stages do not read the streams charged to the
lookup comparisons. The result also covers verifier prefixes that reject. -/
theorem comparisonProfiled_checkedScheduleStreams
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (start : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (selectedPacket : comparisonProfiled_checkedPacket binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening))
    (world : World) (initial : NativeTranscriptFraming.Framed start) :
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    ComparisonRadixStreamBudgets (selected.schedule binding) start world ⟨0, 0, 0, 0⟩ 0 := by
  intro selected
  obtain ⟨accEq, monoEq, postEq, afterEq, _⟩ :=
    comparisonProfiled_checkedPacket_installedStages binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate original opening selectedPacket
  unfold comparisonProfiled_checkedPacket at selectedPacket
  have ⟨frames, preserveFinal⟩ := comparisonProfiled_checkedStageCoverage binding true start.input.length
    fieldFuel openingFuel mask accumulator monomialAt extraction _ original opening selectedPacket accEq monoEq
    postEq afterEq start world initial
  obtain ⟨_, _, _, bindingFits, responseFits, _, _, packetFits, sourceFits, lookupLimits, nttFits, accFits, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) selectedPacket
  let built := selected.schedule binding
  have beforeFramed (count : ℕ) (output : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.before.take count) start) world).run.1 = some output) :
      NativeTranscriptFraming.Framed output := by
    have included : built.before.Sublist (selected.knownInputArithmeticStages binding) := by
      simp only [CalibratedMonomialScheduleInput.knownInputArithmeticStages, built, List.append_assoc]
      exact List.sublist_append_left _ _
    have invariant := radixParentAfter_preserves (fun _ => built.before.take count) (fun _ => start)
      NativeTranscriptFraming.Framed world initial
      (fun stage member input framed output accepted =>
        (selected.knownInputArithmeticStages_preserves binding world accumulator
          (monomialAt original.openingFuel) extraction opening accEq monoEq packetFits responseFits
          sourceFits accFits nttFits bindingFits stage (included.subset ((List.take_sublist _ _).subset member))
          input output framed accepted).1)
    simpa only [radixParentAfter, reached, Option.getD_some] using invariant
  let prefixStages := built.before ++ [built.leftHalf.stage .helper .source] ++ built.between ++
    [built.rightHalf.stage .helper .source]
  let linear := ((calibrateRadixPair selected.final).components (Or.inl rfl) selected.finalFits .finalSource).1
  let leftLinear := ((calibrateRadixPair selected.left).components (Or.inr rfl) selected.leftFits .source).1
  have leftOrder : built.before = selected.blindRadixPrefix binding false ++ [leftLinear] := rfl
  have leftLast : built.before.drop 2 = [leftLinear] := by
    rw [leftOrder]
    rfl
  have leftQuiet (input : NativeTranscript.Transcript)
      (entered : (run (runVerifierStages (built.before.take 2) start) world).run.1 = some input) :
      ComparisonStreamKeyExclusions (runVerifierStages (built.before.drop 2) input) world := by
    have valid := beforeFramed 2 input entered
    let pair := selected.left
    have quiet : ComparisonStreamKeyExclusions (leftLinear.runFrom input) world :=
      NativeBabyBearRadixProgram.babyBearRadixLinearStage_streamExclusions pair.parameters .source 8
        (Or.inr rfl) (by decide) pair.count pair.fieldFuel pair.openingFuel pair.countFits packetFits.1.count
        pair.input pair.digits pair.borrows pair.values pair.responses pair.columns input world valid
        responseFits.2.2.2.2.2.2.1
    rw [leftLast]
    exact ⟨by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.compression,
      by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.reciprocal,
      fun n => by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.equality n,
      by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.scalar⟩
  let blindNtt := NativeBabyBearRadixProgram.babyBearBlindRotationNttStage selected.hadamard
    selected.fieldFuel selected.openingFuel selected.blind
  have leftTail : built.before.drop 1 = [blindNtt] ++ built.before.drop 2 := by
    rw [leftOrder]
    rfl
  have leftThroughNtt : built.before.take 2 = built.before.take 1 ++ [blindNtt] := by
    rw [leftOrder]
    rfl
  have beforeQuiet (input : NativeTranscript.Transcript)
      (entered : (run (runVerifierStages (built.before.take 1) start) world).run.1 = some input) :
      ComparisonStreamKeyExclusions (runVerifierStages (built.before.drop 1) input) world := by
    have valid := beforeFramed 1 input entered
    have quiet : ComparisonStreamKeyExclusions (blindNtt.runFrom input) world :=
      NativeBabyBearRadixProgram.babyBearBlindRotationNttStage_streamExclusions selected.hadamard
        selected.fieldFuel selected.openingFuel selected.blind input world
        (fun slot => (nttFits.2.2 slot).blindChecked) valid
    rw [leftTail]
    apply streamExclusions_append _ _ input world (singletonStreamExclusions blindNtt input world quiet)
    intro next reached
    apply leftQuiet next
    rw [leftThroughNtt]
    exact runStages_reaches_append _ _ start input next world entered reached
  let hadamard := NativeBabyBearRadixProgram.babyBearPbsHadamardStage selected.fieldFuel selected.openingFuel
    selected.hadamard
  have hadamardFirst : built.before.take 1 = [hadamard] := rfl
  have hadamardKeys : ComparisonStreamKeyExclusions (hadamard.runFrom start) world :=
    NativeBabyBearRadixProgram.babyBearPbsHadamardStage_streamExclusions selected.fieldFuel selected.openingFuel
      selected.hadamard start world initial responseFits.2.2.2.1
  have hadamardQuiet : ComparisonStreamKeyExclusions
      (runVerifierStages (built.before.take 1) start) world := by
    rw [hadamardFirst]
    exact singletonStreamExclusions hadamard start world hadamardKeys
  have before := streamExclusions_append _ _ start world hadamardQuiet beforeQuiet
  rw [List.take_append_drop] at before
  refine ComparisonRadixStreamBudgets.of_reachedExclusions built start world before
    (selected.betweenStreamExclusions binding start
      world frames packetFits.2.1.count responseFits.2.2.2.2.2.2.2) ?_
    (frames.afterFinalExtractionStreamExclusions extraction binding
      afterEq responseFits.2.2.2.2.1)
  have shape : built.beforeFinal =
      [accumulator.stage original.fieldFuel original.openingFuel,
        NativeBabyBearRadixProgram.babyBearMonomialNttStage original.fieldFuel original.openingFuel original.monomial,
        (monomialAt original.openingFuel).stage original.monomial,
        NativeBabyBearRadixProgram.babyBearKeySwitchBindingStage binding,
        babyBearKeySwitchKnownInputBindingStage original.final.parameters original.final.input
          (babyBearKeySwitchKnownInputWords mask),
        babyBearKeySwitchKnownInputOpeningStage mask original.final.parameters
          fieldFuel openingFuel original.final.input opening,
        NativeBabyBearRadixProgram.babyBearKeySwitchNttStage binding
          original.fieldFuel original.openingFuel original.calls,
        NativeBabyBearRadixProgram.babyBearKeySwitchProductStage binding
          original.productFuel original.openingFuel
          (NativeBabyBearRadixProgram.babyBearKeySwitchProductEvaluations original.calls) original.product,
        linear] := by
    have a : selected.beforeMonomial = _ := accEq
    have m : selected.monomialProduct = _ := monoEq
    have p : selected.keySwitchAfterProduct = [] := postEq
    simp only [built, CalibratedMonomialScheduleInput.schedule, calibratedMonomialComparisonSchedule,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithMonomialNtt,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithHadamardAndKeySwitchProduct,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithKeySwitchProduct,
      NativeBabyBearRadixProgram.pbsComparisonScheduleWithKeySwitchNtt,
      NativeBabyBearRadixProgram.pbsComparisonSchedule, a, m, p]
    rfl
  have block : (built.beforeFinal.drop 4).take 2 = selected.keySwitchInput := by rw [shape]; rfl
  have last : built.beforeFinal.drop 8 = [linear] := by rw [shape]; rfl
  have atSix : built.beforeFinal.take 6 = built.beforeFinal.take 3 ++ (built.beforeFinal.drop 3).take 3 := by
    rw [shape]; rfl
  have atEight : built.beforeFinal.take 8 = built.beforeFinal.take 6 ++ (built.beforeFinal.drop 6).take 2 := by
    rw [shape]; rfl
  intro input entered
  let accCall := accumulator
  let accStage := accCall.stage original.fieldFuel original.openingFuel
  have firstStage : built.beforeFinal.take 1 = [accStage] := by
    rw [shape]
    rfl
  have initialOrder : built.beforeFinal.take 3 =
      built.beforeFinal.take 1 ++ (built.beforeFinal.drop 1).take 2 := by
    rw [shape]
    rfl
  let rightPrefix := built.before ++ [built.leftHalf.stage .helper .source] ++ built.between
  obtain ⟨rightInput, reachedRight, finishedRight, _⟩ :=
    NativeBabyBearRadixProgram.acceptedSchedule_splitTrace rightPrefix
      [built.rightHalf.stage .helper .source] start input world (by
        simpa only [prefixStages, rightPrefix, List.append_assoc] using entered)
  rw [singleStage_run] at finishedRight
  have rightFrames := frames.right rightInput reachedRight
  have rightLimits : ComparisonLookupWorkLimits built.rightHalf := lookupLimits.2.1
  have fit := rightFrames.callFits
  have rightExt := rightLimits.accepted_extends rightInput input world .helper .source
    fit.preflight (fun state => calibratedRadixPair_payloadFrames_of_prepared original.right (Or.inr rfl)
      original.rightFits .source rightInput world state rightLimits sourceFits.2.1) fit.built (fit.widthEq.le.trans (by decide))
    fit.calibrated finishedRight
  have inputFramed := NativeTranscriptFraming.of_extension fit.framed rightExt.1
  have finalFramed (count : ℕ) (output : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.beforeFinal.take count) input) world).run.1 = some output) :
      NativeTranscriptFraming.Framed output := by
    have invariant := radixParentAfter_preserves (fun _ => built.beforeFinal.take count) (fun _ => input)
      NativeTranscriptFraming.Framed world inputFramed
      (fun stage member upstream framed downstream finished =>
        preserveFinal stage ((List.take_sublist _ _).subset member) upstream downstream framed finished)
    simpa only [radixParentAfter, reached, Option.getD_some] using invariant
  have knownQuiet (middle : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.beforeFinal.take 4) input) world).run.1 = some middle) :
      ComparisonStreamKeyExclusions (runVerifierStages ((built.beforeFinal.drop 4).take 2) middle) world := by
    rw [block]
    exact NativeBabyBearRadixProgram.babyBearKeySwitchKnownInputStages_streamExclusions mask selected.final.parameters
      fieldFuel openingFuel selected.final.input opening middle world
      (finalFramed 4 _ reached) responseFits.1
  have linearQuiet (middle : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.beforeFinal.take 8) input) world).run.1 = some middle) :
      ComparisonStreamKeyExclusions (runVerifierStages (built.beforeFinal.drop 8) middle) world := by
    let pair := selected.final
    have quiet : ComparisonStreamKeyExclusions (linear.runFrom middle) world :=
      NativeBabyBearRadixProgram.babyBearRadixLinearStage_streamExclusions pair.parameters .finalSource
        5 (Or.inl rfl) (by decide) pair.count pair.fieldFuel pair.openingFuel pair.countFits packetFits.2.2.1.count
        pair.input pair.digits pair.borrows pair.values pair.responses pair.columns middle world
        (finalFramed 8 _ reached) responseFits.2.2.2.2.2.1
    rw [last]
    exact ⟨by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.compression,
      by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.reciprocal,
      fun n => by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.equality n,
      by simpa only [LookupFactorKeyBudget, singleStage_run] using quiet.scalar⟩
  let bindingStage := NativeBabyBearRadixProgram.babyBearKeySwitchBindingStage binding
  have bindingBlock : (built.beforeFinal.drop 3).take 3 =
      [bindingStage] ++ (built.beforeFinal.drop 4).take 2 := by
    rw [shape]
    rfl
  have atFour : built.beforeFinal.take 4 = built.beforeFinal.take 3 ++ [bindingStage] := by
    rw [shape]
    rfl
  have bindingQuiet (middle : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.beforeFinal.take 3) input) world).run.1 = some middle) :
      ComparisonStreamKeyExclusions (runVerifierStages ((built.beforeFinal.drop 3).take 3) middle) world := by
    have noReads : ComparisonStreamKeyExclusions (bindingStage.runFrom middle) world :=
      ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
        fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩
    rw [bindingBlock]
    apply streamExclusions_append _ _ middle world (singletonStreamExclusions bindingStage middle world noReads)
    intro bound accepted
    apply knownQuiet bound
    rw [atFour]
    exact runStages_reaches_append _ _ input middle bound world reached accepted
  have accKeys : ComparisonStreamKeyExclusions (accStage.runFrom input) world :=
    accCall.streamExclusions accFits.checked original.fieldFuel original.openingFuel input world inputFramed
  have accQuiet : ComparisonStreamKeyExclusions (runVerifierStages (built.beforeFinal.take 1) input) world := by
    rw [firstStage]
    exact singletonStreamExclusions accStage input world accKeys
  let monoNtt := NativeBabyBearRadixProgram.babyBearMonomialNttStage selected.fieldFuel
    selected.openingFuel selected.monomial
  let keyNtt := NativeBabyBearRadixProgram.babyBearKeySwitchNttStage binding selected.fieldFuel
    selected.openingFuel selected.calls
  have monoOrder : (built.beforeFinal.drop 1).take 2 =
      [monoNtt] ++ (built.beforeFinal.drop 2).take 1 := by rw [shape]; rfl
  have keyOrder : (built.beforeFinal.drop 6).take 2 =
      [keyNtt] ++ (built.beforeFinal.drop 7).take 1 := by rw [shape]; rfl
  have monoQuiet (middle : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.beforeFinal.take 1) input) world).run.1 = some middle) :
      ComparisonStreamKeyExclusions (runVerifierStages ((built.beforeFinal.drop 1).take 2) middle) world := by
    rw [firstStage, singleStage_run] at reached
    have covered := accCall.coverage accFits.checked original.fieldFuel original.openingFuel input world inputFramed
    have quiet : ComparisonStreamKeyExclusions (monoNtt.runFrom middle) world :=
      NativeBabyBearRadixProgram.babyBearMonomialNttStage_streamExclusions selected.fieldFuel selected.openingFuel
        selected.monomial middle world (fun side => (nttFits.1 side).blindChecked)
        (covered.2.2.1.2 middle reached)
    rw [monoOrder]
    apply streamExclusions_append _ _ middle world (singletonStreamExclusions monoNtt middle world quiet)
    intro next accepted
    rw [singleStage_run] at accepted
    have extension := comparisonBlindNttCalls_extends [selected.monomial false, selected.monomial true]
      selected.fieldFuel selected.openingFuel world middle next (by
        intro call member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact (nttFits.1 false).blindChecked
        · exact (nttFits.1 true).blindChecked) accepted
    have nextFramed := NativeTranscriptFraming.of_extension (covered.2.2.1.2 middle reached) extension
    let packet := monomialAt original.openingFuel
    have stage : (built.beforeFinal.drop 2).take 1 = [packet.stage selected.monomial] := by rw [shape]; rfl
    rw [stage]
    exact singletonStreamExclusions _ next world
      (NativeBabyBearRadixProgram.babyBearMonomialProductStage_streamExclusions packet.zeroFuel
        packet.openingFuel next world packet.rotations selected.monomial packet.first packet.messages packet.values
        packet.openings nextFramed responseFits.2.2.1)
  have keyQuiet (middle : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (built.beforeFinal.take 6) input) world).run.1 = some middle) :
      ComparisonStreamKeyExclusions (runVerifierStages ((built.beforeFinal.drop 6).take 2) middle) world := by
    have ready := finalFramed 6 _ reached
    have quiet : ComparisonStreamKeyExclusions (keyNtt.runFrom middle) world :=
      NativeBabyBearRadixProgram.babyBearKeySwitchNttStage_streamExclusions binding selected.fieldFuel
        selected.openingFuel selected.calls middle world (fun slot => (nttFits.2.1 slot).keySwitchChecked) ready
    rw [keyOrder]
    apply streamExclusions_append _ _ middle world (singletonStreamExclusions keyNtt middle world quiet)
    intro next accepted
    rw [singleStage_run] at accepted
    have nextFramed := ((NativeBabyBearRadixProgram.babyBearKeySwitchNttStage_coverage binding
      selected.fieldFuel selected.openingFuel middle world selected.calls
      (fun slot => (nttFits.2.1 slot).keySwitchChecked) ready).2.2 next accepted).1
    let evaluations := NativeBabyBearRadixProgram.babyBearKeySwitchProductEvaluations selected.calls
    let product := NativeBabyBearRadixProgram.babyBearKeySwitchProductStage binding
      selected.productFuel selected.openingFuel evaluations selected.product
    have stage : (built.beforeFinal.drop 7).take 1 = [product] := by rw [shape]; rfl
    rw [stage]
    exact singletonStreamExclusions product next world
      (NativeBabyBearRadixProgram.babyBearKeySwitchProductStage_streamExclusions binding
        selected.productFuel selected.openingFuel evaluations selected.product next world nextFramed responseFits.2.1)
  have throughMono := streamExclusions_append _ _ input world accQuiet monoQuiet
  rw [← initialOrder] at throughMono
  have throughBinding := streamExclusions_append _ _ input world throughMono bindingQuiet
  rw [← atSix] at throughBinding
  have throughProduct := streamExclusions_append _ _ input world throughBinding keyQuiet
  rw [← atEight] at throughProduct
  have complete := streamExclusions_append _ _ input world throughProduct linearQuiet
  rwa [List.take_append_drop] at complete

open NativeBabyBearLookupRegistry (ComparisonSchedule) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening) in
/-- Build the schedule with the mask decoded from the bound ciphertext. -/
noncomputable def comparisonProfiled_scheduleOfPacket (binding : NativeBabyBearKeySwitchBinding.Binding)
    (fieldFuel openingFuel : ℕ)
    (packet : BabyBearBoundCiphertexts 728 binding →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (decoded : BabyBearBoundCiphertexts 728 binding) : Option ComparisonSchedule :=
  (packet decoded).map fun (original, opening) =>
    (original.withKnownInput ((NativePBS.bias decoded.final) false) opening fieldFuel openingFuel).schedule binding

open NativeBabyBearLookupRegistry (ScalarKeyBudget) in
open NativeBabyBearLookupLogBudget (Entries InputBytes EqualityKeyBudget compressionReadHeader reciprocalReadHeader) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening BabyBearBoundCiphertexts
  OpeningCoverage BatchCoverage) in
open ClosedByteMachineBabyBearFieldWork (roleRate) in
/-- The profiled verifier with the checked schedule constructor satisfies
the observation, byte, and charged stream budgets in each oracle world. -/
theorem comparisonProfiled_checkedVerifierBudgets
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (claimed : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (switchKey : NativeGoldPbsSetupWire.SwitchingKey) (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (fieldFuel openingFuel : ℕ) (world : World)
    (sources : BabyBearBoundCiphertexts 728 binding → AccumulatorMatrixSoundness.Sources BabyBear 8 7 10)
    (accumulator : ∀ decoded, BabyBearAccumulatorCall (sources decoded))
    (monomialAt : ℕ → BabyBearMonomialProductStageInput)
    (extraction : BabyBearBoundCiphertexts 728 binding → BabyBearExtractionStageInput)
    (candidate : BabyBearBoundCiphertexts 728 binding →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening)) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let packet := fun decoded => comparisonProfiled_checkedPacket binding switchKey blindKey setup.parent
      fieldFuel openingFuel (accumulator decoded) monomialAt (extraction decoded) (candidate decoded)
    let construct := comparisonProfiled_scheduleOfPacket binding fieldFuel openingFuel packet
    let verify := comparisonProfiledScheduleVerifier queries setup claimed binding construct
    let fields := (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) +
      (114 * roleRate .source + 66 * roleRate .finalSource)
    (Entries verify world (2 ^ 64) ∧ InputBytes verify world (2 ^ 132)) ∧
    OpeningCoverage verify world setup.parent.profile fields 87 ∧ BatchCoverage verify world 141 ∧
    (LookupFactorKeyBudget verify world compressionReadHeader (2 ^ 23) ∧
      LookupFactorKeyBudget verify world reciprocalReadHeader (2 ^ 18)) ∧
    ScalarKeyBudget verify world 189 ∧
    ∀ n : ℕ, n ≤ 63 → EqualityKeyBudget verify world n 15 := by
  intro setup packet construct verify fields
  apply comparisonProfiledScheduleVerifier_budgets_ofReachedSchedule queries key claimed binding construct fields
    ⟨2 ^ 45, 2 ^ 33, 2 ^ 45, 2 ^ 39⟩ ⟨0, 0, 0, 0⟩ (2 ^ 47) 0 (by decide) (by decide) world
  intro decoded schedule _ made
  obtain ⟨⟨original, opening⟩, selected, rfl⟩ := Option.map_eq_some_iff.mp made
  have framed : NativeTranscriptFraming.Framed setup.parent := by
    change NativeTranscriptFraming.Framed (run (comparisonProfiledSetup queries key) world).run.1.parent
    rw [comparisonProfiledSetup_run]
    exact comparisonBabyBearProfileParent_framed queries _
  let mask := (NativePBS.bias decoded.final) false
  obtain ⟨compression, left, right, final, bytes, openings, batches⟩ :=
    comparisonProfiled_checkedScheduleBudgets binding switchKey blindKey setup.parent fieldFuel openingFuel mask
      (accumulator decoded) monomialAt (extraction decoded) (candidate decoded) original opening selected world framed
  have streams := comparisonProfiled_checkedScheduleStreams binding switchKey blindKey setup.parent fieldFuel openingFuel
    mask (accumulator decoded) monomialAt (extraction decoded) (candidate decoded) original opening selected world framed
  exact ⟨compression, left, right, final, bytes, openings, batches, streams⟩

open NativeBabyBearLookupRegistry (runVerifierStages) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening babyBearDecodeBoundCiphertexts
  babyBearTranscriptOutput) in
/-- Recover the packet and the exact accepting stage execution from a wrong
output of the profiled experiment. The stage log is included in that experiment. -/
theorem comparisonProfiled_wrongOutput_packet (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (fieldFuel openingFuel : ℕ)
    (packet : (setup : ComparisonProfiledSetup) → (state : State) →
      BabyBearBoundCiphertexts 728 (binding setup state) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (expected : NativePublic.Ciphertext babyBearModulus 728) (world : World) :
    let construct := fun setup state =>
      comparisonProfiled_scheduleOfPacket (binding setup state) fieldFuel openingFuel (packet setup state)
    let verify := fun setup state => comparisonProfiledScheduleVerifier queries setup (claimed setup state)
      (binding setup state) (construct setup state)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let state := (run (take code (publicData setup) fuel (initialise code privateData)) world).run.1
    (∃ returned, (run ambient world).run.1 = some returned ∧ babyBearTranscriptOutput 728 returned ≠ some expected) →
    claimed setup state = setup.parent.profile ∧
    ∃ (decoded : BabyBearBoundCiphertexts 728 (binding setup state))
      (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening) (returned : NativeTranscript.Transcript),
      babyBearDecodeBoundCiphertexts 728 (binding setup state) = some decoded ∧
      packet setup state decoded = some (original, opening) ∧
      let selected := original.withKnownInput ((NativePBS.bias decoded.final) false) opening fieldFuel openingFuel
      let stages := runVerifierStages (selected.schedule (binding setup state)).stages setup.parent
      (run stages world).run.1 = some returned ∧
      (run stages world).run.2.Sublist (run ambient world).run.2 ∧
      babyBearTranscriptOutput 728 returned ≠ some expected := by
  intro construct verify ambient setup state outcome
  obtain ⟨returned, accepted, wrong⟩ := outcome
  obtain ⟨profile, decoded, schedule, read, made, reached, included⟩ :=
    comparisonProfiled_acceptedSchedule queries key code publicData privateData fuel claimed binding construct
      world returned accepted
  change (packet setup state decoded).map _ = some schedule at made
  obtain ⟨⟨original, opening⟩, selected, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨profile, decoded, original, opening, returned, read, selected, reached, included, wrong⟩

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening
  radixParentAfter radixParentAfter_preserves) in
/-- The checked prefixes leading to the accumulator and key-switch
binding retain the framing and profile of the starting transcript. -/
theorem comparisonProfiled_checkedKnownParents
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (start : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (selectedPacket : comparisonProfiled_checkedPacket binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening))
    (world : World) (initial : NativeTranscriptFraming.Framed start) :
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let valid := fun stages => let parent := radixParentAfter (fun _ => stages) (fun _ => start) world
      NativeTranscriptFraming.Framed parent ∧ parent.profile = start.profile
    valid (selected.knownInputPrefix binding) ∧
      valid (selected.knownInputPrefix binding).dropLast ∧ valid (selected.accumulatorPrefix binding) ∧
      valid (selected.knownInputPrefix binding ++ selected.keySwitchInput) ∧
      valid (selected.finalMaskLayout binding).earlier ∧
      (∀ source, valid (selected.blindRadixPrefix binding source)) := by
  intro selected validAt
  obtain ⟨accEq, monoEq, postEq, afterEq, _⟩ :=
    comparisonProfiled_checkedPacket_installedStages binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate original opening selectedPacket
  unfold comparisonProfiled_checkedPacket at selectedPacket
  have ⟨frames, _⟩ := comparisonProfiled_checkedStageCoverage binding true start.input.length
    fieldFuel openingFuel mask accumulator monomialAt extraction _ original opening selectedPacket accEq monoEq
    postEq afterEq start world initial
  obtain ⟨_, _, _, bindingFits, responseFits, _, _, packetFits, sourceFits, _, nttFits, accFits, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) selectedPacket
  let schedule := selected.schedule binding
  let valid := fun input : NativeTranscript.Transcript =>
    NativeTranscriptFraming.Framed input ∧ input.profile = start.profile
  have ready : valid start := ⟨initial, rfl⟩
  let left := [schedule.leftHalf.stage .helper .source]
  let right := [schedule.rightHalf.stage .helper .source]
  let middle := (schedule.before ++ left) ++ schedule.between
  let after := selected.beforeMonomial ++
    [NativeBabyBearRadixProgram.babyBearMonomialNttStage selected.fieldFuel selected.openingFuel selected.monomial] ++
    selected.monomialProduct
  let bindStage := [NativeBabyBearRadixProgram.babyBearKeySwitchBindingStage binding]
  have known : selected.knownInputPrefix binding = ((middle ++ right) ++ after) ++ bindStage := by
    simp only [CalibratedMonomialScheduleInput.knownInputPrefix, middle, left, right, schedule, after, bindStage, List.append_assoc]
  have arithmetic : selected.knownInputArithmeticStages binding =
      schedule.before ++ schedule.between ++ after ++ bindStage := by
    simp only [CalibratedMonomialScheduleInput.knownInputArithmeticStages, schedule, after, bindStage,
      List.append_assoc]
  have preserve (stages : List NativeBabyBearLookupRegistry.VerifierStage)
      (included : stages.Sublist (selected.knownInputArithmeticStages binding)) :
      ∀ stage ∈ stages, ∀ input, valid input → ∀ output,
        (run (stage.runFrom input) world).run.1 = some output → valid output :=
    fun stage member input current output accepted => by
      obtain ⟨framed, profile⟩ := selected.knownInputArithmeticStages_preserves binding world accumulator
        (monomialAt original.openingFuel) extraction opening accEq monoEq packetFits responseFits sourceFits
        accFits nttFits bindingFits stage (included.subset member) input output current.1 accepted
      exact ⟨framed, profile.trans current.2⟩
  have beforeValid := radixParentAfter_preserves (fun _ => schedule.before) (fun _ => start)
    valid world ready (preserve _ (by
      simp only [arithmetic, List.append_assoc]
      exact List.sublist_append_left _ _))
  have reachedProfile (stages : List NativeBabyBearLookupRegistry.VerifierStage)
      (invariant : valid (radixParentAfter (fun _ => stages) (fun _ => start) world))
      (input : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages stages start) world).run.1 = some input) :
      input.profile = start.profile := by
    have inputValid : valid input := by
      simpa only [radixParentAfter, reached, Option.getD_some] using invariant
    exact inputValid.2
  have leftValid : valid (radixParentAfter (fun _ => schedule.before ++ left) (fun _ => start) world) := by
    exact radixParentAfter_lookup_preserves schedule.before schedule.leftHalf .helper .source
      start world ready.1 (reachedProfile _ beforeValid) frames.left
  have middleValid : valid (radixParentAfter (fun _ => middle) (fun _ => start) world) :=
    radixParentAfter_append_preserves _ _ start world valid ready leftValid (preserve _ (by
      simp only [arithmetic, List.append_assoc]
      exact (List.sublist_append_left schedule.between (after ++ bindStage)).trans
        (List.sublist_append_right _ _)))
  have rightValid : valid (radixParentAfter (fun _ => middle ++ right) (fun _ => start) world) := by
    exact radixParentAfter_lookup_preserves middle schedule.rightHalf .helper .source start world
      ready.1 (reachedProfile _ middleValid) (fun input entered => frames.right input (by
        simpa only [middle, left, List.append_assoc] using entered))
  have continued := radixParentAfter_append_preserves (middle ++ right) after start world valid
    ready rightValid (preserve _ (by
      simp only [arithmetic, List.append_assoc]
      exact (List.sublist_append_left after bindStage).trans
        ((List.sublist_append_right schedule.between _).trans (List.sublist_append_right schedule.before _))))
  have throughBinding := radixParentAfter_append_preserves ((middle ++ right) ++ after) bindStage
    start world valid ready continued
    (preserve _ (by
      simp only [arithmetic, List.append_assoc]
      exact (List.sublist_append_right after bindStage).trans
        ((List.sublist_append_right schedule.between _).trans (List.sublist_append_right schedule.before _))))
  have knownValid : validAt (selected.knownInputPrefix binding) := by
    simpa only [validAt, known] using throughBinding
  let suffix := (selected.finalMaskLayout binding).earlier.drop (selected.knownInputPrefix binding).length
  have inputPrefix : selected.keySwitchInput <+: suffix := by
    simpa only [suffix, List.drop_left] using
      (selected.keySwitchNttPrefix_le_finalMask binding).drop (selected.knownInputPrefix binding).length
  have preserveSuffix (stages : List VerifierStage) (included : stages.Sublist suffix) :
      ∀ stage ∈ stages, ∀ input, valid input → ∀ output,
        (run (stage.runFrom input) world).run.1 = some output → valid output := by
    intro stage member input current output accepted
    have extension := (original.finalMaskSuffix_extends binding mask opening fieldFuel openingFuel world
      responseFits.1 responseFits.2.1 (fun slot => (nttFits.2.1 slot).keySwitchChecked) postEq
      stage (included.subset member) input output accepted).extends
    have framed := NativeTranscriptFraming.of_extension current.1 extension
    obtain ⟨_, _, _, profile⟩ := extension
    exact ⟨framed, profile.trans current.2⟩
  have throughInput := radixParentAfter_append_preserves (selected.knownInputPrefix binding) selected.keySwitchInput
    start world valid ready knownValid (preserveSuffix _ inputPrefix.sublist)
  have suffixEq : selected.knownInputPrefix binding ++ suffix = (selected.finalMaskLayout binding).earlier := by
    have knownPrefix := (List.prefix_append _ _).trans (selected.keySwitchNttPrefix_le_finalMask binding)
    have split := List.take_append_drop (selected.knownInputPrefix binding).length (selected.finalMaskLayout binding).earlier
    rw [← List.prefix_iff_eq_take.mp knownPrefix] at split
    exact split
  have throughFinal := radixParentAfter_append_preserves (selected.knownInputPrefix binding) suffix
    start world valid ready knownValid (preserveSuffix _ (List.Sublist.refl _))
  refine ⟨knownValid, ?_, ?_, throughInput, ?_, ?_⟩
  · have base : (selected.knownInputPrefix binding).dropLast = (middle ++ right) ++ after := by
      simp only [known, bindStage, List.dropLast_concat]
    simpa only [validAt, base] using continued
  · have accPrefix : selected.accumulatorPrefix binding = middle ++ right := by
      simp only [CalibratedMonomialScheduleInput.accumulatorPrefix, middle, left, right, schedule, List.append_assoc]
    simpa only [validAt, accPrefix] using rightValid
  · simpa only [validAt, radixParentAfter, suffixEq] using throughFinal
  · intro source
    cases source
    · have within : (selected.blindRadixPrefix binding false).Sublist
          (selected.knownInputArithmeticStages binding) := by
        have before : (selected.blindRadixPrefix binding false) <+: schedule.before := by
          let linear := ((calibrateRadixPair selected.left).components (Or.inr rfl) selected.leftFits .source).1
          exact List.prefix_append (selected.blindRadixPrefix binding false) [linear]
        apply before.sublist.trans
        simp only [arithmetic, List.append_assoc]
        exact List.sublist_append_left _ _
      exact radixParentAfter_preserves (fun _ => selected.blindRadixPrefix binding false)
        (fun _ => start) valid world ready (preserve _ within)
    · simpa only [validAt, CalibratedMonomialScheduleInput.blindRadixPrefix, ite_true, schedule, left] using leftValid

open NativeBabyBearLookupRegistry (runVerifierStages ScalarHealingGood) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  BabyBearExtractionArithmeticFailure SharedOpeningFailure babyBearBoundAccumulator_bytes babyBearBoundOutput_eq_some
  babyBearTranscriptOutput babyBearExtractionReferenceIncrement babyBearExtractionMask babyBearExtractionTarget radixHalves) in
/-- Recover the arithmetic equation for the decoded output from the checked
extraction stage, with failure events evaluated on the profiled experiment. -/
theorem comparisonProfiled_checkedExtractionEquation {A : Type} (ambient : Program A)
    (world : World) (dummy : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (switchKey : NativeGoldPbsSetupWire.SwitchingKey) (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (start returned : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ)
    (decoded : BabyBearBoundCiphertexts 728 binding)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources) (monomialAt : ℕ → BabyBearMonomialProductStageInput)
    (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (checked : comparisonProfiled_checkedPacket binding switchKey blindKey start fieldFuel openingFuel
      accumulator monomialAt (extraction.withBoundCiphertexts decoded) candidate = some (original, opening))
    (initial : NativeTranscriptFraming.Framed start)
    (good : ScalarHealingGood ambient world dummy)
    (noOpening : ¬ SharedOpeningFailure ambient world start.profile dummy)
    (noExtraction : world ∉ BabyBearExtractionArithmeticFailure ambient dummy 728) :
    let mask := (NativePBS.bias decoded.final) false
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let schedule := selected.schedule binding
    let packet := extraction.withBoundCiphertexts decoded
    (run (runVerifierStages schedule.stages start) world).run.1 = some returned →
    (run (runVerifierStages schedule.stages start) world).run.2.Sublist (run ambient world).run.2 →
    ComparisonExtractionBinding binding packet world ∧
      babyBearTranscriptOutput 728 returned = some decoded.output ∧
      ∀ slot, radixHalves (babyBearExtractionReferenceIncrement ambient world dummy
        (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput packet.parameters), packet.root)) slot *
          babyBearExtractionMask 728 slot =
          babyBearExtractionTarget (by decide : 0 < 728) decoded.final decoded.output slot := by
  intro mask selected schedule packet accepted included
  have prefixes := comparisonProfiled_checkedKnownParents binding switchKey blindKey start fieldFuel openingFuel
    mask accumulator monomialAt packet candidate original opening checked world initial
  have baseValid (base : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (selected.knownInputPrefix binding).dropLast start) world).run.1 = some base) :
      NativeTranscriptFraming.Framed base ∧ base.profile = start.profile := by
    let stages := (selected.knownInputPrefix binding).dropLast
    have same : NativeBabyBearRadixProgram.radixParentAfter (fun _ => stages) (fun _ => start) world = base := by
      change (run (runVerifierStages stages start) world).run.1.getD start = base
      change (run (runVerifierStages stages start) world).run.1 = some base at reached
      rw [reached]
      rfl
    exact same ▸ prefixes.2.1
  have budgets := comparisonProfiled_checkedScheduleBudgets binding switchKey blindKey start fieldFuel openingFuel
    mask accumulator monomialAt packet candidate original opening checked world initial
  obtain ⟨_, _, postEq, suffix, _⟩ :=
    comparisonProfiled_checkedPacket_installedStages binding switchKey blindKey start fieldFuel openingFuel
      accumulator monomialAt packet candidate original opening checked
  unfold comparisonProfiled_checkedPacket at checked
  obtain ⟨_, _, degree, bindingFits, frames, _, _, packetFits, sourceCalibration, _, nttFits, _, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) checked
  obtain ⟨inputFits, productFits, _, _, extractionFits, finalFits, _⟩ := frames
  have bindPacket (increment : NativeBabyBearKeySwitchBinding.incrementSource binding 7 = some
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput packet.parameters), packet.root)) :
      ComparisonExtractionBinding binding packet world :=
    ⟨rfl, degree, increment,
      ⟨babyBearBoundAccumulator_bytes binding decoded.final decoded.finalDecoded,
        (babyBearBoundOutput_eq_some binding decoded.output).mp decoded.outputDecoded⟩,
      sourceCalibration.2.2.2.2.2, bindingFits, extractionFits⟩
  obtain ⟨bound, equation⟩ := original.withKnownInput_extractionEquation binding mask opening fieldFuel openingFuel
    packet ambient world dummy start returned bindPacket inputFits productFits finalFits packetFits.2.2.1.count
    (fun slot => (nttFits.2.1 slot).keySwitchChecked) postEq suffix accepted included baseValid
    _ _ budgets.1 good noOpening noExtraction
  exact ⟨bound, bound.decodedEquation decoded ambient dummy returned equation⟩

open NativeBabyBearLookupRegistry (runVerifierStages ScalarHealingGood) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening radixParentAfter
  SharedOpeningFailure babyBearNttArithmeticFailure babyBearNttRootsAt babyBearKeySwitchNttTransform
  BabyBearProductArithmeticFailure) in
/-- Recover the key-switch NTT and product relations using the reached
checked prefix and the same failure events as the profiled experiment. -/
theorem comparisonProfiled_checkedKeySwitchRelations {A : Type} (ambient : Program A)
    (dummy : Digest) (returned : NativeTranscript.Transcript)
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (start : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (selectedPacket : comparisonProfiled_checkedPacket binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening))
    (world : World) (initial : NativeTranscriptFraming.Framed start)
    (good : ScalarHealingGood ambient world dummy)
    (noOpening : ¬ SharedOpeningFailure ambient world start.profile dummy)
    (noNtt : world ∉ babyBearNttArithmeticFailure ambient start.profile dummy
      (babyBearNttRootsAt dummy 3) (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val))
      babyBearKeySwitchNttTransform)
    (noProduct : world ∉ BabyBearProductArithmeticFailure ambient dummy) :
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let stages := runVerifierStages (selected.schedule binding).stages start
    (run stages world).run.1 = some returned →
    (run stages world).run.2.Sublist (run ambient world).run.2 →
    ComparisonKeySwitchNttRelations selected ambient world dummy ∧
      ComparisonKeySwitchProductRelation selected ambient world dummy := by
  intro selected stages accepted included
  have prefixes := comparisonProfiled_checkedKnownParents binding key blindKey start fieldFuel openingFuel
    mask accumulator monomialAt extraction candidate original opening selectedPacket world initial
  unfold comparisonProfiled_checkedPacket at selectedPacket
  obtain ⟨_, _, _, _, frames, _, _, _, sourceFits, _, nttFits, _, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) selectedPacket
  have prefixValid (reached : NativeTranscript.Transcript)
      (entered : (run (runVerifierStages
        (selected.knownInputPrefix binding ++ selected.keySwitchInput) start) world).run.1 = some reached) :
      NativeTranscriptFraming.Framed reached ∧ reached.profile = start.profile := by
    let prefixStages := selected.knownInputPrefix binding ++ selected.keySwitchInput
    have same : radixParentAfter (fun _ => prefixStages) (fun _ => start) world = reached := by
      change (run (runVerifierStages prefixStages start) world).run.1.getD start = reached
      change (run (runVerifierStages prefixStages start) world).run.1 = some reached at entered
      rw [entered]
      rfl
    exact same ▸ prefixes.2.2.2.1
  exact selected.acceptedKeySwitchRelations binding ambient start returned world dummy
    (fun slot => (nttFits.2.1 slot).keySwitchChecked) sourceFits.2.2.2.1 frames.2.1
    accepted included prefixValid good noOpening noNtt noProduct

/-- The public-key commitment log is the initial segment of the joint experiment. -/
theorem comparisonProfiledExperiment_keyLog {A : Type} (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : ComparisonProfiledSetup → State → Program A)
    (world : World) :
    ∃ suffix, (run (comparisonProfiledExperiment queries key code publicData privateData fuel verify) world).run.2 =
      (run (comparisonPublicKeyCommitments key) world).run.2 ++ suffix := by
  rw [comparisonProfiledExperiment_run, comparisonProfiledSetup_run]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

open NativeBabyBearLookupRegistry (runVerifierStages ScalarHealingGood) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening) in
/-- An accepting checked schedule uses the switching and blind-rotation
keys published by setup, with their reference rows in the joint log. -/
theorem comparisonProfiled_checkedPublicKeys {A : Type} (ambient : Program A)
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (world : World) (dummy : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (switchTemplate : NativeGoldPbsSetupWire.SwitchingKey) (blindTemplate : NativeGoldPbsSetupWire.BinaryKey)
    (returned : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (keyLog : ∃ suffix, (run ambient world).run.2 = (run (comparisonPublicKeyCommitments key) world).run.2 ++ suffix)
    (good : ScalarHealingGood ambient world dummy) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let switching := comparisonPublishSwitchingKey switchTemplate setup.roots
    let blind := comparisonPublishBlindKey blindTemplate setup.roots
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let stages := runVerifierStages (selected.schedule binding).stages setup.parent
    comparisonProfiled_checkedPacket binding switching blind setup.parent fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening) →
    (run stages world).run.1 = some returned →
    (run stages world).run.2.Sublist (run ambient world).run.2 →
    ComparisonPublicSwitchingKey ambient world dummy binding.key key.switching ∧
      ComparisonPublicBlindKey ambient world dummy blind key.blind := by
  intro setup switching blind selected stages checked accepted included
  obtain ⟨suffix, trace⟩ := keyLog
  obtain ⟨accEq, monoEq, postEq, afterEq, blindWire⟩ :=
    comparisonProfiled_checkedPacket_installedStages binding switching blind setup.parent fieldFuel openingFuel
      accumulator monomialAt extraction candidate original opening checked
  unfold comparisonProfiled_checkedPacket at checked
  have chosen := (checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) checked).1
  have keyChecked := (checkComparisonAccumulatorRoots_some accumulator.roots _ (original, opening) chosen).1
  have keyEq : switching = binding.key := checkComparisonPublicKey_eq _ _ _ _ keyChecked
  have rootsEq : setup.roots = (run (comparisonPublicKeyCommitments key) world).run.1 := by
    change (run (comparisonProfiledSetup queries key) world).run.1.roots = _
    rw [comparisonProfiledSetup_run]
  obtain ⟨switchRoots, blindRoots⟩ := comparisonPublishedKeys_roots key world switchTemplate blindTemplate
  have switchingPublished : binding.key.roots.val = (run (comparisonPublicKeyCommitments key) world).run.1.1 := by
    rw [← keyEq]
    change (comparisonPublishSwitchingKey switchTemplate setup.roots).roots.val = _
    rw [rootsEq]
    exact switchRoots
  have blindPublished : blind.roots.val = (run (comparisonPublicKeyCommitments key) world).run.1.2 := by
    change (comparisonPublishBlindKey blindTemplate setup.roots).roots.val = _
    rw [rootsEq]
    exact blindRoots
  have initial : NativeTranscriptFraming.Framed setup.parent := by
    change NativeTranscriptFraming.Framed (run (comparisonProfiledSetup queries key) world).run.1.parent
    rw [comparisonProfiledSetup_run]
    exact comparisonBabyBearProfileParent_framed queries _
  have ⟨coverage, preserve⟩ := comparisonProfiled_checkedStageCoverage binding true setup.parent.input.length
    fieldFuel openingFuel mask accumulator monomialAt extraction _ original opening checked accEq monoEq postEq afterEq
    setup.parent world initial
  exact comparisonPublicKeys_of_accepted_schedule ambient world dummy key binding blind suffix trace
    switchingPublished blindPublished good selected blindWire setup.parent returned initial accepted included
    coverage.toComparisonLookupStageCoverage
    (fun stage member input framed output reached => preserve stage member input output framed reached)

open NativeBabyBearLookupRegistry (runVerifierStages ScalarHealingGood) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening
  babyBearPublicAccumulatorSources babyBearPublicBlindRotations babyBearBlindRotationRow SharedOpeningFailure
  babyBearBlindRotationEndpointFailure radixParentAfter linearPrefix_accepted_counts) in
/-- Canonical blind digits and the published blind key determine the decoded
accumulator endpoint of an accepting checked schedule. -/
theorem comparisonProfiled_checkedBlindEndpoint {A : Type} (ambient : Program A)
    (world : World) (dummy : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (switchKey : NativeGoldPbsSetupWire.SwitchingKey) (blind : NativeGoldPbsSetupWire.BinaryKey)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (start returned : NativeTranscript.Transcript) (fieldFuel openingFuel stride : ℕ)
    (input : NativePBS.Inputs babyBearModulus 728) (final : NativeBlindRotation.Cipher babyBearModulus 1024)
    (sources : Fin 7 → AccumulatorMatrixSoundness.Table BabyBear 8 7 10)
    (accumulator : BabyBearAccumulatorCall (babyBearPublicAccumulatorSources stride input final sources))
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (checked : comparisonProfiled_checkedPacket binding switchKey blind start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening))
    (rotations : (monomialAt original.openingFuel).rotations = babyBearPublicBlindRotations stride input)
    (monomialFuel : (monomialAt original.openingFuel).openingFuel = original.openingFuel)
    (trusted : ComparisonPublicBlindKey ambient world dummy blind key.blind)
    (initial : NativeTranscriptFraming.Framed start) (good : ScalarHealingGood ambient world dummy)
    (noOpening : ¬ SharedOpeningFailure ambient world start.profile dummy)
    (noEndpoint : world ∉ babyBearBlindRotationEndpointFailure ambient start.profile dummy
      (babyBearPublicBlindRotations stride input)) :
    let mask := (NativePBS.bias final) false
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let stages := runVerifierStages (selected.schedule binding).stages start
    (run stages world).run.1 = some returned →
    (run stages world).run.2.Sublist (run ambient world).run.2 →
    (∀ (source : Bool) (round : Fin 728) (half : Bool) (cell : MatrixFold.Cube 7) (lane : Fin 8)
        (limb : Fin (canonicalRadixDigitCount 8 (by decide))),
      let pair := if source then selected.right else selected.left
      let tables := comparisonBlindRadixTables ambient world dummy pair
      let address := NTTSourceQuery.join 7 11 cell (babyBearBlindRotationRow round half)
      (tables (DecompositionLinear.digit limb) address lane).val =
        (tables DecompositionLinear.input address lane).val / (2 ^ 8) ^ limb.val % (2 ^ 8)) →
    let front := NativePublic.frontend (n := 1024) stride input.1 input.2
    final = NativeBlindRotation.run 8 (NativePBS.controls key front) (NativePBS.initial front) := by
  intro mask selected stages accepted included canonical
  have prefixes := comparisonProfiled_checkedKnownParents binding switchKey blind start fieldFuel openingFuel
    mask accumulator monomialAt extraction candidate original opening checked world initial
  have coverage := (comparisonProfiled_checkedScheduleBudgets binding switchKey blind start fieldFuel openingFuel
    mask accumulator monomialAt extraction candidate original opening checked world initial).1
  obtain ⟨accEq, monoEq, _, _, blindRoots⟩ :=
    comparisonProfiled_checkedPacket_installedStages binding switchKey blind start fieldFuel openingFuel
      accumulator monomialAt extraction candidate original opening checked
  unfold comparisonProfiled_checkedPacket at checked
  obtain ⟨chosen, _, _, _, frames, _, _, _, sourceFits, _, nttFits, accFits, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) checked
  have roots : ComparisonAccumulatorRoots accumulator.roots selected :=
    (checkComparisonAccumulatorRoots_some accumulator.roots _ (original, opening) chosen).2
  have links : ComparisonBlindSourceLinks selected stride input final sources accumulator (monomialAt original.openingFuel) :=
    ⟨accFits.checked, fun slot => (nttFits.2.2 slot).blindChecked, fun side => (nttFits.1 side).blindChecked,
      frames.2.2.1, sourceFits.2.2.2.2.1, frames.2.2.2.1⟩
  have counts (source : Bool) : (if source then selected.right else selected.left).borrows.length =
      canonicalRadixDigitCount 8 (by decide) + 1 := by
    obtain ⟨_, parent, lookupParent, _, _, linearAccepted, _, _, _⟩ :=
      selected.acceptedBlindRadix binding ambient world source start returned coverage accepted included
    let pair := if source then selected.right else selected.left
    exact (linearPrefix_accepted_counts pair.parameters 8 (Or.inr rfl) (by decide) pair.count
      pair.fieldFuel pair.openingFuel pair.countFits parent pair.input pair.digits pair.borrows
      pair.values pair.responses pair.columns world lookupParent linearAccepted).2
  have parentValid (parent : NativeTranscript.Transcript)
      (reached : (run (runVerifierStages (selected.accumulatorPrefix binding) start) world).run.1 = some parent) :
      NativeTranscriptFraming.Framed parent ∧ parent.profile = start.profile := by
    have same : radixParentAfter (fun _ => selected.accumulatorPrefix binding) (fun _ => start) world = parent := by
      change (run (runVerifierStages (selected.accumulatorPrefix binding) start) world).run.1.getD start = parent
      rw [reached]
      rfl
    exact same ▸ prefixes.2.2.1
  exact selected.acceptedBlindEndpoint binding ambient world dummy start returned stride input key final sources accumulator
    (monomialAt original.openingFuel) accEq monoEq rotations monomialFuel roots blind trusted blindRoots links
    counts canonical initial parentValid good noOpening noEndpoint accepted included

open NativeBabyBearLookupRegistry (VerifierStage ComparisonScalarSizes ScalarHealingGood runVerifierStages) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionCoverage SurroundingEntries) in
open NativeBabyBearRadixProgram (babyBearBlindRotationRow radixParentAfter canonicalRadixDigitCount_eight
  SharedOpeningFailure ComparisonAlgebraFailure) in
/-- Every blind coefficient is canonical, or an accepting schedule reaches
one of the failures charged by the profiled blind radix checks. -/
theorem comparisonProfiled_classifyBlindDigits {A : Type} (ambient : Program A) (world : World) (dummy : Digest)
    (selection : World → CalibratedMonomialScheduleInput)
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (start : World → NativeTranscript.Transcript) (returned : NativeTranscript.Transcript)
    (earlier : Bool → World → List VerifierStage)
    (prefixEq : ∀ source, earlier source world = (selection world).blindRadixPrefix (binding world) source)
    (parents : ∀ source w,
      NativeTranscriptFraming.Framed (radixParentAfter (earlier source) start w) ∧
        (radixParentAfter (earlier source) start w).profile = (start w).profile)
    {surrounding : SurroundingEntries} {extra : ℕ} :
    let selected := selection world
    let schedule := selected.schedule (binding world)
    let pairAt := fun source w => if source then (selection w).right else (selection w).left
    ∀ (sizes : ∀ source, ComparisonScalarSizes (withCalibratedComparisonFuel (pairAt source world).comparison) .helper .source),
    (∀ source, (pairAt source world).fieldFuel ≤ 2 ^ 20) →
    ComparisonCompressionCoverage schedule (start world) world surrounding extra →
    (run (runVerifierStages schedule.stages (start world)) world).run.1 = some returned →
    (run (runVerifierStages schedule.stages (start world)) world).run.2.Sublist (run ambient world).run.2 →
    ScalarHealingGood ambient world dummy →
    (∀ (source : Bool) (round : Fin 728) (half : Bool) (cell : MatrixFold.Cube 7) (lane : Fin 8)
        (limb : Fin (canonicalRadixDigitCount 8 (by decide))),
      let tables := comparisonBlindRadixTables ambient world dummy (pairAt source world)
      let address := NTTSourceQuery.join 7 11 cell (babyBearBlindRotationRow round half)
      (tables (DecompositionLinear.digit limb) address lane).val =
        (tables DecompositionLinear.input address lane).val / (2 ^ 8) ^ limb.val % (2 ^ 8)) ∨
    SharedOpeningFailure ambient world (start world).profile dummy ∨
    (∃ (source : Bool) (position : ℕ),
      (ProfiledRadixLinearContext.ofRadix (fun w => (start w).profile) (2 ^ 20) .source (Or.inl rfl)
        8 (by decide) (by rw [canonicalRadixDigitCount_eight]; decide)
        (radixParentAfter (earlier source) start) (fun w => (pairAt source w).parameters) (fun w => (pairAt source w).input)
        (fun w => (pairAt source w).digits) (fun w => (pairAt source w).borrows)
        (fun w => (parents source w).1) (fun w => (parents source w).2)).StopAt ambient world dummy position) ∨
    ∃ source, ComparisonAlgebraFailure ambient world ((sizes source).geometry (Or.inl rfl) (Or.inl rfl)) dummy := by
  classical
  intro selected schedule pairAt sizes fuelFits coverage accepted included good
  by_cases canonical : ∀ (source : Bool) (round : Fin 728) (half : Bool) (cell : MatrixFold.Cube 7) (lane : Fin 8)
        (limb : Fin (canonicalRadixDigitCount 8 (by decide))),
      let tables := comparisonBlindRadixTables ambient world dummy (pairAt source world)
      let address := NTTSourceQuery.join 7 11 cell (babyBearBlindRotationRow round half)
      (tables (DecompositionLinear.digit limb) address lane).val =
        (tables DecompositionLinear.input address lane).val / (2 ^ 8) ^ limb.val % (2 ^ 8)
  · exact Or.inl canonical
  · push Not at canonical
    obtain ⟨source, round, half, cell, lane, limb, mismatch⟩ := canonical
    let cells := NativeBrakedownCalibration.left .babyBear .source +
      (NativeBrakedownCalibration.roleVariables .babyBear .source - NativeBrakedownCalibration.left .babyBear .source)
    have dimension : cells = 18 := by decide
    let coordinate := NTTSourceQuery.join 7 11 cell (babyBearBlindRotationRow round half)
    let point : MatrixFold.Cube cells := Eq.ndrec (motive := MatrixFold.Cube) coordinate dimension.symm
    let pair := pairAt source world
    have active := selected.blindRadixActiveAddresses source round half cell lane (sizes source)
    change (comparisonBlindRadixTables ambient world dummy pair (DecompositionLinear.digit limb) coordinate lane).val ≠
      (comparisonBlindRadixTables ambient world dummy pair DecompositionLinear.input coordinate lane).val /
        (2 ^ 8) ^ limb.val % (2 ^ 8) at mismatch
    rw [comparisonBlindRadix_at_cast, comparisonBlindRadix_at_cast] at mismatch
    have classified := comparisonProfiled_classifyBlindRadixDigit selected (binding world) ambient world dummy source
      start returned (earlier source) (prefixEq source) (parents source)
      (fun w => (pairAt source w).parameters) (fun w => (pairAt source w).input)
      (fun w => (pairAt source w).digits) (fun w => (pairAt source w).borrows)
      (2 ^ 20) coverage accepted included good point lane limb
      (fuelFits source) rfl rfl rfl rfl (sizes source) active mismatch
    rcases classified with opening | ⟨position, stopped⟩ | algebra
    · exact Or.inr (Or.inl opening)
    · exact Or.inr (Or.inr (Or.inl ⟨source, position, stopped⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨source, algebra⟩))

open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearKeySwitchProductOpening) in
/-- The three reached radix checks fit the fuel charged by the profiled stopping bound. -/
theorem comparisonProfiled_checkedRadixFuelCaps
    (binding : NativeBabyBearKeySwitchBinding.Binding) (key : NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : NativeGoldPbsSetupWire.BinaryKey)
    (start : NativeTranscript.Transcript) (fieldFuel openingFuel : ℕ) (mask : Fin 1024 → BabyBear)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources)
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (selectedPacket : comparisonProfiled_checkedPacket binding key blindKey start fieldFuel openingFuel
      accumulator monomialAt extraction candidate = some (original, opening)) :
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    (∀ source : Bool, (if source then selected.right else selected.left).fieldFuel ≤ 2 ^ 20) ∧
      selected.final.fieldFuel ≤ 2 ^ 20 := by
  intro selected
  unfold comparisonProfiled_checkedPacket at selectedPacket
  obtain ⟨_, _, _, _, _, _, _, packetFits, _, _, _, _, _⟩ :=
    checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) selectedPacket
  obtain ⟨left, right, final, _⟩ := packetFits
  refine ⟨?_, final.fieldFuel⟩
  intro source
  cases source
  · exact left.fieldFuel
  · exact right.fieldFuel

open NativeBabyBearLookupRegistry (runVerifierStages ScalarHealingGood ScalarHealingGeometry) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  BabyBearExtractionArithmeticFailure SharedOpeningFailure babyBearTranscriptOutput linearPrefix_accepted_counts
  wrongOutput_finalMaskWrongDigit FinalMaskWrongDigit) in
/-- Once the blind endpoint is correct, an accepted incorrect output of the
checked schedule determines a wrong digit in the final mask. -/
theorem comparisonProfiled_checkedFinalMaskWrongDigit {A : Type} (ambient : Program A) (world : World)
    (dummy : Digest) (binding : NativeBabyBearKeySwitchBinding.Binding)
    (switchKey : NativeGoldPbsSetupWire.SwitchingKey) (blind : NativeGoldPbsSetupWire.BinaryKey)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (start returned : NativeTranscript.Transcript) (fieldFuel openingFuel stride : ℕ)
    (input : NativePBS.Inputs babyBearModulus 728) (decoded : BabyBearBoundCiphertexts 728 binding)
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (accumulator : BabyBearAccumulatorCall sources) (monomialAt : ℕ → BabyBearMonomialProductStageInput)
    (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (checked : comparisonProfiled_checkedPacket binding switchKey blind start fieldFuel openingFuel
      accumulator monomialAt (extraction.withBoundCiphertexts decoded) candidate = some (original, opening))
    (trusted : ComparisonPublicSwitchingKey ambient world dummy binding.key key.switching)
    (endpoint : let front := NativePublic.frontend (n := 1024) stride input.1 input.2
      decoded.final = NativeBlindRotation.run 8 (NativePBS.controls key front) (NativePBS.initial front))
    (initial : NativeTranscriptFraming.Framed start) (good : ScalarHealingGood ambient world dummy)
    (noOpening : ¬ SharedOpeningFailure ambient world start.profile dummy)
    (noExtraction : world ∉ BabyBearExtractionArithmeticFailure ambient dummy 728) :
    let mask := (NativePBS.bias decoded.final) false
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let stages := runVerifierStages (selected.schedule binding).stages start
    let pair := selected.final
    ∀ (geometry : ScalarHealingGeometry (withCalibratedComparisonFuel pair.comparison).params)
      (finalRole : geometry.source = .finalSource),
    (run stages world).run.1 = some returned →
    (run stages world).run.2.Sublist (run ambient world).run.2 →
    ComparisonKeySwitchNttRelations selected ambient world dummy →
    ComparisonKeySwitchProductRelation selected ambient world dummy →
    babyBearTranscriptOutput 728 returned ≠ some (CanonicalPBS.evaluate 8 5 stride (by decide) key input) →
    FinalMaskWrongDigit ambient world dummy mask pair.parameters pair.digits pair.borrows geometry finalRole := by
  intro mask selected stages pair geometry finalRole accepted included ntt product wrong
  obtain ⟨bound, outputEq, extracted⟩ :=
    comparisonProfiled_checkedExtractionEquation ambient world dummy binding switchKey blind start returned
      fieldFuel openingFuel decoded accumulator monomialAt extraction candidate original opening checked initial
      good noOpening noExtraction accepted included
  have decodedWrong : decoded.output ≠ CanonicalPBS.evaluate 8 5 stride (by decide) key input := by
    intro equal
    exact wrong (outputEq.trans (congrArg some equal))
  unfold comparisonProfiled_checkedPacket at checked
  have radixRoots : ComparisonBoundRoots binding selected :=
    (checkComparisonBoundRoots_some _ _ _ _ _ _ _ _ _ (original, opening) checked).2.1
  have keyRoots := selected.acceptedKeySwitchRoots binding start returned world accepted
  have incrementRoot := keyRoots.incrementRoot _ bound.increment
  let layout := selected.finalMaskLayout binding
  obtain ⟨linearParent, lookupParent, _, _, linearAccepted, _, _, _, _, _⟩ :=
    layout.acceptedTail start returned accepted included
  have counts := linearPrefix_accepted_counts pair.parameters 5 (Or.inl rfl) (by decide) pair.count
    pair.fieldFuel pair.openingFuel pair.countFits linearParent pair.input pair.digits pair.borrows
    pair.values pair.responses pair.columns world lookupParent linearAccepted
  have digitLinks := ntt.digits radixRoots keyRoots counts.2 mask geometry finalRole
  exact wrongOutput_finalMaskWrongDigit ambient world dummy pair.parameters pair.digits pair.borrows geometry finalRole
    NativeNTTRoots.babyBearMain NativeNTTRoots.babyBearMain_primitive 8 stride (by decide) (by decide)
    key input decoded.final _ (comparisonKeySwitchStage selected ambient world dummy) decoded.output endpoint
    product.stage (trusted.productRows keyRoots) (ntt.increment _ incrementRoot) extracted digitLinks decodedWrong

open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearDecodeBoundCiphertexts) in
/-- Use the exact packet selected by the verifier to describe its known-input
opening. When selection fails, the trace uses an empty prefix. -/
noncomputable def comparisonProfiled_knownInputTraceOfPacket
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (packet : (world : World) → BabyBearBoundCiphertexts 728 (binding world) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) : KnownInputTrace :=
  let selected := fun world => (babyBearDecodeBoundCiphertexts 728 (binding world)).bind fun decoded =>
    (packet world decoded).map fun (original, opening) =>
      let mask := (NativePBS.bias decoded.final) false
      (original.withKnownInput mask opening fallback.fieldFuel fallback.openingFuel, mask, opening)
  { fallback with
    root := fun world => ((selected world).map fun entry => entry.1.final.input).getD (fallback.root world)
    parameters := fun world => ((selected world).map fun entry => entry.1.final.parameters).getD (fallback.parameters world)
    mask := fun world => ((selected world).map fun entry => entry.2.1).getD (fallback.mask world)
    opening := fun world => ((selected world).map fun entry => entry.2.2).getD (fallback.opening world)
    earlier := fun world => ((selected world).map fun entry => entry.1.knownInputPrefix (binding world)).getD []
    following := fun world => ((selected world).map fun entry => entry.1.knownInputSuffix (binding world)).getD [] }

open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearDecodeBoundCiphertexts) in
theorem comparisonProfiled_knownInputTraceOfPacket_stages
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (packet : (world : World) → BabyBearBoundCiphertexts 728 (binding world) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) (world : World)
    (decoded : BabyBearBoundCiphertexts 728 (binding world))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (read : babyBearDecodeBoundCiphertexts 728 (binding world) = some decoded)
    (checked : packet world decoded = some (original, opening)) :
    let trace := comparisonProfiled_knownInputTraceOfPacket binding packet fallback
    let mask := (NativePBS.bias decoded.final) false
    let selected := original.withKnownInput mask opening fallback.fieldFuel fallback.openingFuel
    trace.stages world = (selected.schedule (binding world)).stages := by
  intro trace mask selected
  apply (selected.knownInputStages (binding world) trace world ?_ ?_ ?_).symm
  all_goals
    simp only [trace, comparisonProfiled_knownInputTraceOfPacket, read, Option.bind_some, checked,
      Option.map_some, Option.getD_some, mask, selected]
    try rfl

open NativeBabyBearLookupRegistry (runVerifierStages) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening) in
/-- An accepting profiled run supplies the stage execution and log inclusion
required by the known-input charge. -/
theorem comparisonProfiled_knownInputTraceOfPacket_reached (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (packet : (setup : ComparisonProfiledSetup) → (state : State) →
      BabyBearBoundCiphertexts 728 (binding setup state) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) (world : World) (returned : NativeTranscript.Transcript) :
    let setup := fun w => (run (comparisonProfiledSetup queries key) w).run.1
    let state := fun w => (run (take code (publicData (setup w)) fuel (initialise code privateData)) w).run.1
    let trace := comparisonProfiled_knownInputTraceOfPacket (fun w => binding (setup w) (state w))
      (fun w => packet (setup w) (state w)) fallback
    let construct := fun setup state => comparisonProfiled_scheduleOfPacket (binding setup state)
      fallback.fieldFuel fallback.openingFuel (packet setup state)
    let verify := fun setup state => comparisonProfiledScheduleVerifier queries setup (claimed setup state)
      (binding setup state) (construct setup state)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let stages := runVerifierStages (trace.stages world) (setup world).parent
    (run ambient world).run.1 = some returned →
    (run stages world).run.1 = some returned ∧ (run stages world).run.2.Sublist (run ambient world).run.2 ∧
      (((NativeBabyBearRadixProgram.babyBearDecodeBoundCiphertexts 728 (binding (setup world) (state world))).bind
        (packet (setup world) (state world))).isSome = true) := by
  intro setup state trace construct verify ambient stages accepted
  obtain ⟨_, decoded, schedule, read, made, reached, included⟩ :=
    comparisonProfiled_acceptedSchedule queries key code publicData privateData fuel claimed binding construct
      world returned accepted
  change (packet (setup world) (state world) decoded).map _ = some schedule at made
  obtain ⟨⟨original, opening⟩, checked, rfl⟩ := Option.map_eq_some_iff.mp made
  have same : trace.stages world = _ :=
    comparisonProfiled_knownInputTraceOfPacket_stages (fun w => binding (setup w) (state w))
      (fun w => packet (setup w) (state w)) fallback world decoded original opening read checked
  dsimp only [stages]
  rw [same]
  refine ⟨reached, included, ?_⟩
  rw [read, Option.bind_some, checked]
  rfl

open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearDecodeBoundCiphertexts) in
/-- The mask and schedule inputs selected by the bound ciphertext decoder. -/
noncomputable def comparisonProfiled_selectedInput
    (binding : NativeBabyBearKeySwitchBinding.Binding)
    (packet : BabyBearBoundCiphertexts 728 binding →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fieldFuel openingFuel : ℕ) : Option CalibratedMonomialScheduleInput :=
  (babyBearDecodeBoundCiphertexts 728 binding).bind fun decoded =>
    (packet decoded).map fun (input, opening) =>
      input.withKnownInput ((NativePBS.bias decoded.final) false) opening fieldFuel openingFuel

open NativeBabyBearLookupRegistry (VerifierStage) in
noncomputable def comparisonProfiled_radixPrefix (binding : NativeBabyBearKeySwitchBinding.Binding)
    (selected : CalibratedMonomialScheduleInput) (check : Fin 3) : List VerifierStage :=
  if check = 2 then (selected.finalMaskLayout binding).earlier
  else selected.blindRadixPrefix binding (decide (check = 1))

private theorem comparisonProfiled_radixPrefix_zero (binding : NativeBabyBearKeySwitchBinding.Binding)
    (selected : CalibratedMonomialScheduleInput) :
    comparisonProfiled_radixPrefix binding selected 0 = selected.blindRadixPrefix binding false := by
  unfold comparisonProfiled_radixPrefix
  rw [ite_eq_right (by decide : (0 : Fin 3) ≠ 2), show decide ((0 : Fin 3) = 1) = false by decide]

private theorem comparisonProfiled_radixPrefix_one (binding : NativeBabyBearKeySwitchBinding.Binding)
    (selected : CalibratedMonomialScheduleInput) :
    comparisonProfiled_radixPrefix binding selected 1 = selected.blindRadixPrefix binding true := by
  unfold comparisonProfiled_radixPrefix
  rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 2), show decide ((1 : Fin 3) = 1) = true by decide]

private theorem comparisonProfiled_radixPrefix_two (binding : NativeBabyBearKeySwitchBinding.Binding)
    (selected : CalibratedMonomialScheduleInput) :
    comparisonProfiled_radixPrefix binding selected 2 = (selected.finalMaskLayout binding).earlier := by
  unfold comparisonProfiled_radixPrefix
  rw [ite_eq_left rfl]

open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening BabyBearAccumulatorCall
  babyBearDecodeBoundCiphertexts radixParentAfter) in
open NativeBabyBearLookupRegistry (runVerifierStages) in
open NativeBabyBearLookupTerminal (SourceBatchCalibration) in
/-- A checked known-input trace has a framed parent in every world and
calibrated parameters whenever packet selection succeeds. -/
theorem comparisonProfiled_checkedKnownInputTrace_valid
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (start : World → NativeTranscript.Transcript)
    (switchKey : World → NativeGoldPbsSetupWire.SwitchingKey)
    (blindKey : World → NativeGoldPbsSetupWire.BinaryKey)
    (sources : (w : World) → BabyBearBoundCiphertexts 728 (binding w) →
      AccumulatorMatrixSoundness.Sources BabyBear 8 7 10)
    (accumulator : ∀ w decoded, BabyBearAccumulatorCall (sources w decoded))
    (monomialAt : World → ℕ → BabyBearMonomialProductStageInput)
    (extraction : (w : World) → BabyBearBoundCiphertexts 728 (binding w) → BabyBearExtractionStageInput)
    (candidate : (w : World) → BabyBearBoundCiphertexts 728 (binding w) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) (world : World) (initial : NativeTranscriptFraming.Framed (start world)) :
    let packet := fun w decoded => comparisonProfiled_checkedPacket (binding w) (switchKey w) (blindKey w) (start w)
      fallback.fieldFuel fallback.openingFuel (accumulator w decoded) (monomialAt w) (extraction w decoded)
      (candidate w decoded)
    let selection := fun w => comparisonProfiled_selectedInput (binding w) (packet w)
      fallback.fieldFuel fallback.openingFuel
    let trace := comparisonProfiled_knownInputTraceOfPacket binding packet fallback
    let parent := radixParentAfter trace.earlier start world
    (NativeTranscriptFraming.Framed parent ∧ parent.profile = (start world).profile) ∧
      (((babyBearDecodeBoundCiphertexts 728 (binding world)).bind (packet world)).isSome →
        SourceBatchCalibration .finalSource (trace.parameters world)) ∧
      (∀ check : Fin 3,
        let earlier := fun w => ((selection w).map
          (fun input => comparisonProfiled_radixPrefix (binding w) input check)).getD []
        let reached := radixParentAfter earlier start world
        NativeTranscriptFraming.Framed reached ∧ reached.profile = (start world).profile) := by
  intro packet selection trace parent
  have emptyPrefix (earlier : World → List NativeBabyBearLookupRegistry.VerifierStage) (empty : earlier world = []) :
      NativeTranscriptFraming.Framed (radixParentAfter earlier start world) ∧
        (radixParentAfter earlier start world).profile = (start world).profile := by
    have same : radixParentAfter earlier start world = start world := by
      change (run (runVerifierStages (earlier world) (start world)) world).run.1.getD (start world) = start world
      rw [empty]
      rfl
    rw [same]
    exact ⟨initial, rfl⟩
  cases read : babyBearDecodeBoundCiphertexts 728 (binding world) with
  | none =>
    refine ⟨emptyPrefix trace.earlier ?_, ?_, ?_⟩
    · simp only [trace, comparisonProfiled_knownInputTraceOfPacket, read, Option.bind_none,
        Option.map_none, Option.getD_none]
    · simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_implies]
    · intro check earlier reached
      apply emptyPrefix earlier
      simp only [earlier, selection, comparisonProfiled_selectedInput, read, Option.bind_none,
        Option.map_none, Option.getD_none]
  | some decoded =>
    cases selectedAt : packet world decoded with
    | none =>
      refine ⟨emptyPrefix trace.earlier ?_, ?_, ?_⟩
      · simp only [trace, comparisonProfiled_knownInputTraceOfPacket, read, Option.bind_some,
          selectedAt, Option.map_none, Option.getD_none]
      · simp only [Option.bind_some, selectedAt, Option.isSome_none, Bool.false_eq_true, false_implies]
      · intro check earlier reached
        apply emptyPrefix earlier
        simp only [earlier, selection, comparisonProfiled_selectedInput, read, Option.bind_some,
          selectedAt, Option.map_none, Option.getD_none]
    | some pair =>
      obtain ⟨original, opening⟩ := pair
      let mask := (NativePBS.bias decoded.final) false
      let selected := original.withKnownInput mask opening fallback.fieldFuel fallback.openingFuel
      have prefixEq : trace.earlier world = selected.knownInputPrefix (binding world) := by
        simp only [trace, comparisonProfiled_knownInputTraceOfPacket, read, Option.bind_some,
          selectedAt, Option.map_some, Option.getD_some, selected, mask]
      have parents := comparisonProfiled_checkedKnownParents (binding world) (switchKey world) (blindKey world)
        (start world) fallback.fieldFuel fallback.openingFuel mask (accumulator world decoded) (monomialAt world)
        (extraction world decoded) (candidate world decoded) original opening selectedAt world initial
      refine ⟨?_, fun _ => ?_, ?_⟩
      · change NativeTranscriptFraming.Framed (radixParentAfter trace.earlier start world) ∧
          (radixParentAfter trace.earlier start world).profile = (start world).profile
        simpa only [radixParentAfter, prefixEq] using parents.1
      · have same : trace.parameters world = original.final.parameters := by
          simp only [trace, comparisonProfiled_knownInputTraceOfPacket, read, Option.bind_some,
            selectedAt, Option.map_some, Option.getD_some]
          rfl
        rw [same]
        change comparisonProfiled_checkedPacket (binding world) (switchKey world) (blindKey world) (start world)
          fallback.fieldFuel fallback.openingFuel (accumulator world decoded) (monomialAt world) (extraction world decoded)
          (candidate world decoded) = some (original, opening) at selectedAt
        unfold comparisonProfiled_checkedPacket at selectedAt
        exact checkComparisonBoundRoots_maskCalibrated _ _ _ _ _ _ _ _ _ (original, opening) selectedAt

      · intro check earlier reached
        have reachedAt : earlier world = comparisonProfiled_radixPrefix (binding world) selected check := by
          simp only [earlier, selection, comparisonProfiled_selectedInput, read, Option.bind_some,
            selectedAt, Option.map_some, Option.getD_some, selected, mask]
        change NativeTranscriptFraming.Framed (radixParentAfter earlier start world) ∧
          (radixParentAfter earlier start world).profile = (start world).profile
        have cases := (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) check
        rcases cases with rfl | rfl | rfl
        · simpa only [radixParentAfter, reachedAt, comparisonProfiled_radixPrefix_zero] using parents.2.2.2.2.2 false
        · simpa only [radixParentAfter, reachedAt, comparisonProfiled_radixPrefix_one] using parents.2.2.2.2.2 true
        · simpa only [radixParentAfter, reachedAt, comparisonProfiled_radixPrefix_two] using parents.2.2.2.2.1

open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening BabyBearAccumulatorCall
  babyBearKeySwitchKnownInputReadHeader babyBearDecodeBoundCiphertexts radixParentAfter) in
open NativeBabyBearLookupLogBudget (lookupFactorReadScore) in
open NativeBabyBearLookupTerminal (SourceBatchCalibration) in
/-- The checked profiled verifier supplies the complete known-input
first-read charge, using the packet selected in the same oracle world. -/
theorem comparisonProfiled_checkedKnownInputCharge
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ) (dummy : Digest)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (switchTemplate : NativeGoldPbsSetupWire.SwitchingKey)
    (blindTemplate : NativeGoldPbsSetupWire.BinaryKey)
    (sources : (setup : ComparisonProfiledSetup) → (state : State) → BabyBearBoundCiphertexts 728 (binding setup state) →
      AccumulatorMatrixSoundness.Sources BabyBear 8 7 10)
    (accumulator : ∀ setup state decoded, BabyBearAccumulatorCall (sources setup state decoded))
    (monomialAt : ComparisonProfiledSetup → State → ℕ → BabyBearMonomialProductStageInput)
    (extraction : (setup : ComparisonProfiledSetup) → (state : State) → BabyBearBoundCiphertexts 728 (binding setup state) →
      BabyBearExtractionStageInput)
    (candidate : (setup : ComparisonProfiledSetup) → (state : State) → BabyBearBoundCiphertexts 728 (binding setup state) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) :
    let setup := fun w => (run (comparisonProfiledSetup queries key) w).run.1
    let state := fun w => (run (take code (publicData (setup w)) fuel (initialise code privateData)) w).run.1
    let packet := fun s st decoded => comparisonProfiled_checkedPacket (binding s st)
      (comparisonPublishSwitchingKey switchTemplate s.roots) (comparisonPublishBlindKey blindTemplate s.roots)
      s.parent fallback.fieldFuel fallback.openingFuel (accumulator s st decoded)
      (monomialAt s st) (extraction s st decoded) (candidate s st decoded)
    let trace := comparisonProfiled_knownInputTraceOfPacket (fun w => binding (setup w) (state w))
      (fun w => packet (setup w) (state w)) fallback
    let construct := fun s st => comparisonProfiled_scheduleOfPacket (binding s st)
      fallback.fieldFuel fallback.openingFuel (packet s st)
    let verify := fun s st => comparisonProfiledScheduleVerifier queries s (claimed s st) (binding s st) (construct s st)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    law {world | world ∈ KnownInputMismatch ambient (setup world).parent.profile dummy (trace.agrees ambient dummy)} ≤
      ∫⁻ world, ∑' position : ℕ, lookupFactorReadScore babyBearKeySwitchKnownInputReadHeader
        (1 / (2 : ENNReal)^216) (OracleProgram.runPrefix position ambient world).run ∂law := by
  intro setup state packet trace construct verify ambient
  have initial (w : World) : NativeTranscriptFraming.Framed (setup w).parent := by
    change NativeTranscriptFraming.Framed (run (comparisonProfiledSetup queries key) w).run.1.parent
    rw [comparisonProfiledSetup_run]
    exact comparisonBabyBearProfileParent_framed queries _
  have valid := fun w => comparisonProfiled_checkedKnownInputTrace_valid
    (fun v => binding (setup v) (state v)) (fun v => (setup v).parent)
    (fun v => comparisonPublishSwitchingKey switchTemplate (setup v).roots)
    (fun v => comparisonPublishBlindKey blindTemplate (setup v).roots)
    (fun v => sources (setup v) (state v)) (fun v => accumulator (setup v) (state v))
    (fun v => monomialAt (setup v) (state v)) (fun v => extraction (setup v) (state v))
    (fun v => candidate (setup v) (state v)) fallback w (initial w)
  have reached := fun w returned accepted =>
    comparisonProfiled_knownInputTraceOfPacket_reached queries key code publicData privateData fuel claimed
      binding packet fallback w returned accepted
  apply comparisonProfiled_knownInputCharge_ofReached trace ambient (fun w => (setup w).parent)
    (fun w => (setup w).parent.profile) dummy (fun w => (valid w).1)
    (comparisonProfiled_profileAt_firstRead_position queries key code publicData privateData fuel verify)
  · intro w member
    obtain ⟨returned, accepted⟩ := member.1
    exact (valid w).2.1 (reached w returned accepted).2.2
  · intro w member
    obtain ⟨returned, accepted⟩ := member.1
    have executed := reached w returned accepted
    exact ⟨returned, executed.1, executed.2.1⟩

open NativeBabyBearRadixProgram (radixParentAfter canonicalRadixDigitCount_eight canonicalRadixDigitCount_five) in
/-- Construct the three radix stopping contexts from the selected packet.
The fallback supplies well-typed source data for worlds that reject. -/
noncomputable def comparisonProfiled_radixChecks
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (start : World → NativeTranscript.Transcript)
    (selection : World → Option CalibratedMonomialScheduleInput)
    (fallback : World → CalibratedMonomialScheduleInput)
    (parents : ∀ (check : Fin 3) world,
      let earlier := fun w => ((selection w).map (fun input => comparisonProfiled_radixPrefix (binding w) input check)).getD []
      let reached := radixParentAfter earlier start world
      NativeTranscriptFraming.Framed reached ∧ reached.profile = (start world).profile) :
    Fin 3 → ProfiledRadixLinearContext (fun w => (start w).profile) :=
  fun check =>
    let earlier := fun w => ((selection w).map (fun input => comparisonProfiled_radixPrefix (binding w) input check)).getD []
    let selected := fun w => (selection w).getD (fallback w)
    let parent := radixParentAfter earlier start
    if check = 2 then
      let pair := fun w => (selected w).final
      ProfiledRadixLinearContext.ofRadix (fun w => (start w).profile) (2 ^ 20)
        .finalSource (Or.inr rfl) 5 (by decide) (by rw [canonicalRadixDigitCount_five])
        parent (fun w => (pair w).parameters) (fun w => (pair w).input)
        (fun w => (pair w).digits) (fun w => (pair w).borrows)
        (fun w => (parents check w).1) (fun w => (parents check w).2)
    else
      let pair := fun w => if check = 1 then (selected w).right else (selected w).left
      ProfiledRadixLinearContext.ofRadix (fun w => (start w).profile) (2 ^ 20)
        .source (Or.inl rfl) 8 (by decide) (by rw [canonicalRadixDigitCount_eight]; decide)
        parent (fun w => (pair w).parameters) (fun w => (pair w).input)
        (fun w => (pair w).digits) (fun w => (pair w).borrows)
        (fun w => (parents check w).1) (fun w => (parents check w).2)

open NativeBabyBearLookupRegistry (ComparisonScalarSizes ScalarHealingGood runVerifierStages) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionCoverage SurroundingEntries) in
open NativeBabyBearRadixProgram (babyBearBlindRotationRow radixParentAfter canonicalRadixDigitCount_eight
  SharedOpeningFailure ComparisonAlgebraFailure) in
/-- The noncanonical blind branch is classified using the same three
world-indexed contexts as the probability bound. -/
theorem comparisonProfiled_classifySelectedBlindDigits {A : Type} (ambient : Program A)
    (world : World) (dummy : Digest)
    (selection : World → Option CalibratedMonomialScheduleInput)
    (fallback : World → CalibratedMonomialScheduleInput)
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (start : World → NativeTranscript.Transcript) (returned : NativeTranscript.Transcript)
    (parents : ∀ (check : Fin 3) w,
      let earlier := fun v => ((selection v).map
        (fun input => comparisonProfiled_radixPrefix (binding v) input check)).getD []
      let reached := radixParentAfter earlier start w
      NativeTranscriptFraming.Framed reached ∧ reached.profile = (start w).profile)
    (selected : CalibratedMonomialScheduleInput) (selectedAt : selection world = some selected)
    {surrounding : SurroundingEntries} {extra : ℕ} :
    let schedule := selected.schedule (binding world)
    let pair := fun source => if source then selected.right else selected.left
    ∀ (sizes : ∀ source, ComparisonScalarSizes (withCalibratedComparisonFuel (pair source).comparison) .helper .source),
    (∀ source, (pair source).fieldFuel ≤ 2 ^ 20) →
    ComparisonCompressionCoverage schedule (start world) world surrounding extra →
    (run (runVerifierStages schedule.stages (start world)) world).run.1 = some returned →
    (run (runVerifierStages schedule.stages (start world)) world).run.2.Sublist (run ambient world).run.2 →
    ScalarHealingGood ambient world dummy →
    (∀ (source : Bool) (round : Fin 728) (half : Bool) (cell : MatrixFold.Cube 7) (lane : Fin 8)
        (limb : Fin (canonicalRadixDigitCount 8 (by decide))),
      let tables := comparisonBlindRadixTables ambient world dummy (pair source)
      let address := NTTSourceQuery.join 7 11 cell (babyBearBlindRotationRow round half)
      (tables (DecompositionLinear.digit limb) address lane).val =
        (tables DecompositionLinear.input address lane).val / (2 ^ 8) ^ limb.val % (2 ^ 8)) ∨
    SharedOpeningFailure ambient world (start world).profile dummy ∨
    (∃ (check : Fin 3) (position : ℕ),
      (comparisonProfiled_radixChecks binding start selection fallback parents check).StopAt ambient world dummy position) ∨
    ∃ source, ComparisonAlgebraFailure ambient world ((sizes source).geometry (Or.inl rfl) (Or.inl rfl)) dummy := by
  intro schedule pair sizes fuelFits coverage accepted included good
  let actual := fun w => (selection w).getD (fallback w)
  have atWorld : actual world = selected := by simp only [actual, selectedAt, Option.getD_some]
  let checkAt : Bool → Fin 3 := fun source => if source then 1 else 0
  let earlier := fun source w => ((selection w).map
    (fun input => comparisonProfiled_radixPrefix (binding w) input (checkAt source))).getD []
  have prefixEq (source : Bool) : earlier source world = (actual world).blindRadixPrefix (binding world) source := by
    cases source <;> simp only [earlier, selectedAt, Option.map_some, Option.getD_some, atWorld, checkAt,
      Bool.false_eq_true, ite_false, ite_true, comparisonProfiled_radixPrefix_zero, comparisonProfiled_radixPrefix_one]
  subst selected
  have classified := comparisonProfiled_classifyBlindDigits ambient world dummy actual binding start returned
    earlier prefixEq (fun source => parents (checkAt source)) (surrounding := surrounding) (extra := extra)
  rcases classified sizes fuelFits coverage accepted included good with canonical | opening | ⟨source, position, stopped⟩ | algebra
  · exact Or.inl canonical
  · exact Or.inr (Or.inl opening)
  · refine Or.inr (Or.inr (Or.inl ⟨checkAt source, position, ?_⟩))
    cases source
    · simpa only [comparisonProfiled_radixChecks, checkAt, earlier, actual, Bool.false_eq_true, ite_false,
        show (0 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 1 by decide] using stopped
    · simpa only [comparisonProfiled_radixChecks, checkAt, earlier, actual, ite_true, ite_false,
        show (1 : Fin 3) ≠ 2 by decide] using stopped
  · exact Or.inr (Or.inr (Or.inr algebra))

open NativeBabyBearLookupRegistry (ScalarHealingGood ScalarHealingGeometry runVerifierStages) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionCoverage SurroundingEntries) in
open NativeBabyBearLinearRisk (linearReferenceSources) in
open NativeBabyBearRadixProgram (radixParentAfter finalMaskMessages SharedOpeningFailure ComparisonAlgebraFailure
  FinalMaskWrongDigit BabyBearExtractionArithmeticFailure) in
/-- A wrong final-mask digit reaches the final radix context used in the
probability bound, or an opening or algebra failure. -/
theorem comparisonProfiled_classifySelectedFinalMask {A : Type} (ambient : Program A)
    (world : World) (dummy : Digest)
    (selection : World → Option CalibratedMonomialScheduleInput)
    (fallback : World → CalibratedMonomialScheduleInput)
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (start : World → NativeTranscript.Transcript) (returned : NativeTranscript.Transcript)
    (parents : ∀ (check : Fin 3) w,
      let earlier := fun v => ((selection v).map
        (fun input => comparisonProfiled_radixPrefix (binding v) input check)).getD []
      let reached := radixParentAfter earlier start w
      NativeTranscriptFraming.Framed reached ∧ reached.profile = (start w).profile)
    (selected : CalibratedMonomialScheduleInput) (selectedAt : selection world = some selected)
    (mask : Fin 1024 → BabyBear)
    (geometry : ScalarHealingGeometry (withCalibratedComparisonFuel selected.final.comparison).params)
    (source : geometry.source = .finalSource) (helper : geometry.helper = .finalHelper)
    {chargedParams : NativeBabyBearLookupChild.Parameters}
    (charged : ScalarHealingGeometry chargedParams)
    (chargedSource : charged.source = .finalSource) (chargedHelper : charged.helper = .finalHelper)
    {surrounding : SurroundingEntries} {extra : ℕ} :
    let schedule := selected.schedule (binding world)
    let pair := selected.final
    schedule.finalLookup.params = chargedParams →
    NativeTranscriptFraming.Framed (start world) →
    pair.fieldFuel ≤ 2 ^ 20 →
    (run (runVerifierStages schedule.stages (start world)) world).run.1 = some returned →
    (run (runVerifierStages schedule.stages (start world)) world).run.2.Sublist (run ambient world).run.2 →
    ScalarHealingGood ambient world dummy →
    linearReferenceSources ambient world .finalSource (Or.inr rfl) dummy (fun _ : Unit =>
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput pair.parameters), pair.input)) () =
        SubclaimSourceLayout.source (front := 4) (suffix := 4) (finalMaskMessages mask) →
    ComparisonCompressionCoverage schedule (start world) world surrounding extra →
    FinalMaskWrongDigit ambient world dummy mask pair.parameters pair.digits pair.borrows geometry source →
    world ∉ BabyBearExtractionArithmeticFailure ambient dummy 728 →
    SharedOpeningFailure ambient world (start world).profile dummy ∨
      (∃ position, (comparisonProfiled_radixChecks binding start selection fallback parents 2).StopAt
        ambient world dummy position) ∨
      ComparisonAlgebraFailure ambient world charged dummy := by
  intro schedule pair chargedLookup initial fuelFits accepted included good agrees covered wrong noExtraction
  let earlier := fun w => ((selection w).map
    (fun input => comparisonProfiled_radixPrefix (binding w) input 2)).getD []
  let finalPair := fun w => ((selection w).getD (fallback w)).final
  have prefixEq : earlier world = (selected.finalMaskLayout (binding world)).earlier := by
    simp only [earlier, selectedAt, Option.map_some, Option.getD_some, comparisonProfiled_radixPrefix_two]
  have pairEq : finalPair world = pair := by
    simp only [finalPair, selectedAt, Option.getD_some, pair]
  have agreesAt : linearReferenceSources ambient world .finalSource (Or.inr rfl) dummy (fun _ : Unit =>
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (finalPair world).parameters),
        (finalPair world).input)) () =
        SubclaimSourceLayout.source (front := 4) (suffix := 4) (finalMaskMessages mask) := by
    simpa only [pairEq] using agrees
  have classified := comparisonProfiled_classifyFinalMaskArithmetic ambient world dummy schedule pair
    selected.finalFits (selected.finalMaskLayout (binding world)) selected.finalLength earlier start (fun _ => mask)
    (fun w => (finalPair w).parameters) (fun w => (finalPair w).input)
    (fun w => (finalPair w).digits) (fun w => (finalPair w).borrows)
    prefixEq (congrArg (·.input) pairEq) (congrArg (·.parameters) pairEq) (congrArg (·.digits) pairEq)
    (congrArg (·.borrows) pairEq) initial (parents 2) (2 ^ 20) fuelFits geometry source helper charged chargedSource
    chargedHelper chargedLookup returned accepted included good agreesAt covered (Or.inl wrong) noExtraction
  rcases classified with opened | ⟨position, stopped⟩ | failed
  · exact Or.inl opened
  · refine Or.inr (Or.inl ⟨position, ?_⟩)
    simpa only [comparisonProfiled_radixChecks, ite_eq_left rfl, ite_true, earlier, finalPair] using stopped
  · exact Or.inr (Or.inr failed)

open NativeBabyBearLookupRegistry (ComparisonScalarSizes ScalarHealingGood ScalarHealingGeometry runVerifierStages) in
open NativeBabyBearLinearRisk (linearReferenceSources) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearPublicAccumulatorSources babyBearPublicBlindRotations babyBearBlindRotationEndpointFailure
  babyBearNttArithmeticFailure babyBearNttRootsAt babyBearKeySwitchNttTransform BabyBearProductArithmeticFailure
  BabyBearExtractionArithmeticFailure SharedOpeningFailure ComparisonAlgebraFailure babyBearTranscriptOutput
  radixParentAfter finalMaskMessages) in
/-- Classify a wrong result of the reached checked schedule after excluding
the known-input, opening, and arithmetic events charged separately. -/
theorem comparisonProfiled_classifyCheckedWrongOutput {A : Type} (ambient : Program A)
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (world : World) (dummy : Digest) (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (selection : World → Option CalibratedMonomialScheduleInput) (fallback : World → CalibratedMonomialScheduleInput)
    (start : World → NativeTranscript.Transcript) (returned : NativeTranscript.Transcript)
    (startAt : start world = (run (comparisonProfiledSetup queries key) world).run.1.parent)
    (parents : ∀ (check : Fin 3) w,
      let earlier := fun v => ((selection v).map
        (fun input => comparisonProfiled_radixPrefix (binding v) input check)).getD []
      let reached := radixParentAfter earlier start w
      NativeTranscriptFraming.Framed reached ∧ reached.profile = (start w).profile)
    (switchTemplate : NativeGoldPbsSetupWire.SwitchingKey) (blindTemplate : NativeGoldPbsSetupWire.BinaryKey)
    (fieldFuel openingFuel stride : ℕ) (input : NativePBS.Inputs babyBearModulus 728)
    (decoded : BabyBearBoundCiphertexts 728 (binding world))
    (sources : Fin 7 → AccumulatorMatrixSoundness.Table BabyBear 8 7 10)
    (accumulator : BabyBearAccumulatorCall (babyBearPublicAccumulatorSources stride input decoded.final sources))
    (monomialAt : ℕ → BabyBearMonomialProductStageInput) (extraction : BabyBearExtractionStageInput)
    (candidate : Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (rotations : (monomialAt original.openingFuel).rotations = babyBearPublicBlindRotations stride input)
    (monomialFuel : (monomialAt original.openingFuel).openingFuel = original.openingFuel)
    (keyLog : ∃ suffix, (run ambient world).run.2 = (run (comparisonPublicKeyCommitments key) world).run.2 ++ suffix)
    (good : ScalarHealingGood ambient world dummy)
    (noOpening : ¬ SharedOpeningFailure ambient world (start world).profile dummy)
    (noEndpoint : world ∉ babyBearBlindRotationEndpointFailure ambient (start world).profile dummy
      (babyBearPublicBlindRotations stride input))
    (noNtt : world ∉ babyBearNttArithmeticFailure ambient (start world).profile dummy
      (babyBearNttRootsAt dummy 3) (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val))
      babyBearKeySwitchNttTransform)
    (noProduct : world ∉ BabyBearProductArithmeticFailure ambient dummy)
    (noExtraction : world ∉ BabyBearExtractionArithmeticFailure ambient dummy 728) :
    let setup := (run (comparisonProfiledSetup queries key) world).run.1
    let switching := comparisonPublishSwitchingKey switchTemplate setup.roots
    let blind := comparisonPublishBlindKey blindTemplate setup.roots
    let mask := (NativePBS.bias decoded.final) false
    let selected := original.withKnownInput mask opening fieldFuel openingFuel
    let built := selected.schedule (binding world)
    let stages := runVerifierStages built.stages (start world)
    let pair := fun (source : Bool) => if source then selected.right else selected.left
    ∀ (blindSizes : ∀ source, ComparisonScalarSizes (withCalibratedComparisonFuel (pair source).comparison) .helper .source)
      (finalSizes : ComparisonScalarSizes (withCalibratedComparisonFuel selected.final.comparison) .finalHelper .finalSource),
    comparisonProfiled_checkedPacket (binding world) switching blind (start world) fieldFuel openingFuel
      accumulator monomialAt (extraction.withBoundCiphertexts decoded) candidate = some (original, opening) →
    selection world = some selected →
    (run stages world).run.1 = some returned →
    (run stages world).run.2.Sublist (run ambient world).run.2 →
    linearReferenceSources ambient world .finalSource (Or.inr rfl) dummy (fun _ : Unit =>
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput selected.final.parameters),
        selected.final.input)) () =
        SubclaimSourceLayout.source (front := 4) (suffix := 4) (finalMaskMessages mask) →
    babyBearTranscriptOutput 728 returned ≠ some (CanonicalPBS.evaluate 8 5 stride (by decide) key input) →
    (∃ (check : Fin 3) (position : ℕ),
      (comparisonProfiled_radixChecks binding start selection fallback parents check).StopAt ambient world dummy position) ∨
    (∃ source, ComparisonAlgebraFailure ambient world ((blindSizes source).geometry (Or.inl rfl) (Or.inl rfl)) dummy) ∨
    ComparisonAlgebraFailure ambient world (finalSizes.geometry (Or.inr rfl) (Or.inr rfl)) dummy := by
  intro setup switching blind mask selected built stages pair blindSizes finalSizes checked selectedAt
    accepted included agrees wrong
  have setupFramed : NativeTranscriptFraming.Framed setup.parent := by
    change NativeTranscriptFraming.Framed (run (comparisonProfiledSetup queries key) world).run.1.parent
    rw [comparisonProfiledSetup_run]
    exact comparisonBabyBearProfileParent_framed queries _
  have initial : NativeTranscriptFraming.Framed (start world) := startAt.symm ▸ setupFramed
  let packet := extraction.withBoundCiphertexts decoded
  have coverage := (comparisonProfiled_checkedScheduleBudgets (binding world) switching blind (start world)
    fieldFuel openingFuel mask accumulator monomialAt packet candidate original opening checked world initial).1
  obtain ⟨blindFuel, finalFuel⟩ := comparisonProfiled_checkedRadixFuelCaps (binding world) switching blind (start world)
    fieldFuel openingFuel mask accumulator monomialAt packet candidate original opening checked
  have split := comparisonProfiled_classifySelectedBlindDigits ambient world dummy selection fallback binding start
    returned parents selected selectedAt blindSizes blindFuel coverage accepted included good
  rcases split with canonical | opened | stopped | failed
  · have checkedSetup : comparisonProfiled_checkedPacket (binding world) switching blind setup.parent
        fieldFuel openingFuel accumulator monomialAt packet candidate = some (original, opening) := by
      rw [← startAt]
      exact checked
    have acceptedSetup : (run (runVerifierStages built.stages setup.parent) world).run.1 = some returned := by
      rw [← startAt]
      exact accepted
    have includedSetup : (run (runVerifierStages built.stages setup.parent) world).run.2.Sublist
        (run ambient world).run.2 := by
      rw [← startAt]
      exact included
    obtain ⟨switchTrusted, blindTrusted⟩ := comparisonProfiled_checkedPublicKeys ambient queries key world dummy
      (binding world) switchTemplate blindTemplate returned fieldFuel openingFuel mask accumulator monomialAt packet
      candidate original opening keyLog good checkedSetup acceptedSetup includedSetup
    have endpoint := comparisonProfiled_checkedBlindEndpoint ambient world dummy (binding world) switching blind key
      (start world) returned fieldFuel openingFuel stride input decoded.final sources accumulator monomialAt packet
      candidate original opening checked rotations monomialFuel blindTrusted initial good noOpening noEndpoint
      accepted included canonical
    obtain ⟨ntt, product⟩ := comparisonProfiled_checkedKeySwitchRelations ambient dummy returned (binding world)
      switching blind (start world) fieldFuel openingFuel mask accumulator monomialAt packet candidate original opening
      checked world initial good noOpening noNtt noProduct accepted included
    let geometry := finalSizes.geometry (Or.inr rfl) (Or.inr rfl)
    have wrongDigit := comparisonProfiled_checkedFinalMaskWrongDigit ambient world dummy (binding world) switching
      blind key (start world) returned fieldFuel openingFuel stride input decoded accumulator monomialAt extraction
      candidate original opening checked switchTrusted endpoint initial good noOpening noExtraction
      geometry rfl accepted included ntt product wrong
    have scheduledParams := congrArg NativeBabyBearLookupRegistry.Invocation.params
      (selected.finalMaskLayout (binding world)).lookup
    have chargedLookup : built.finalLookup.params = (withCalibratedComparisonFuel selected.final.comparison).params :=
      scheduledParams
    have final := comparisonProfiled_classifySelectedFinalMask ambient world dummy selection fallback binding start
      returned parents selected selectedAt mask geometry rfl rfl geometry rfl rfl chargedLookup initial finalFuel
      accepted included good agrees coverage wrongDigit noExtraction
    rcases final with opened | ⟨position, stopped⟩ | failed
    · exact (noOpening opened).elim
    · exact Or.inl ⟨2, position, stopped⟩
    · exact Or.inr (Or.inr failed)
  · exact (noOpening opened).elim
  · exact Or.inl stopped
  · exact Or.inr (Or.inl failed)

open NativeBabyBearLookupRegistry (ComparisonSchedule ComparisonScalarSizes) in
open NativeBabyBearRadixProgram (ComparisonAlgebraFailure comparisonAlgebraFailure_of_roles) in
/-- The arithmetic classifier's local geometries carry the same parameters
as the scheduled calls charged by the joint algebra bound. -/
theorem comparisonProfiled_localAlgebraFailure_charged {S : Type}
    (attacker : Program (S × State)) (choose : (S × State) → ComparisonSchedule)
    (sizes : ∀ state, (choose state).ScalarSizes)
    (ambient : Program (Option NativeTranscript.Transcript)) (dummy : Digest) (world : World)
    (good : NativeBabyBearLookupRegistry.ScalarHealingGood ambient world dummy)
    (binding : NativeBabyBearKeySwitchBinding.Binding) (selected : CalibratedMonomialScheduleInput)
    (chosen : choose (run attacker world).run.1 = selected.schedule binding) :
    let pair := fun (source : Bool) => if source then selected.right else selected.left
    ∀ (blindSizes : ∀ source, ComparisonScalarSizes (withCalibratedComparisonFuel (pair source).comparison) .helper .source)
      (finalSizes : ComparisonScalarSizes (withCalibratedComparisonFuel selected.final.comparison) .finalHelper .finalSource),
      ((∃ source, ComparisonAlgebraFailure ambient world ((blindSizes source).geometry (Or.inl rfl) (Or.inl rfl)) dummy) ∨
        ComparisonAlgebraFailure ambient world (finalSizes.geometry (Or.inr rfl) (Or.inr rfl)) dummy) →
      world ∈ comparisonAdaptiveAlgebraFailures attacker choose sizes ambient dummy := by
  intro pair blindSizes finalSizes failure
  let shape := sizes (run attacker world).run.1
  apply comparisonAdaptiveAlgebraFailures_of_call attacker choose sizes ambient dummy world good
  rcases failure with ⟨source, failed⟩ | failed
  · cases source
    · have parameters := congrArg (fun schedule : ComparisonSchedule => schedule.leftHalf.params) chosen
      exact Or.inl (comparisonAlgebraFailure_of_roles ambient world _ (shape.left.geometry (Or.inl rfl) (Or.inl rfl))
        dummy parameters.symm rfl rfl failed)
    · have parameters := congrArg (fun schedule : ComparisonSchedule => schedule.rightHalf.params) chosen
      exact Or.inr (Or.inl (comparisonAlgebraFailure_of_roles ambient world _
        (shape.right.geometry (Or.inl rfl) (Or.inl rfl)) dummy parameters.symm rfl rfl failed))
  · have parameters := congrArg (fun schedule : ComparisonSchedule => schedule.finalLookup.params) chosen
    exact Or.inr (Or.inr (comparisonAlgebraFailure_of_roles ambient world _
      (shape.final.geometry (Or.inr rfl) (Or.inr rfl)) dummy parameters.symm rfl rfl failed))

open NativeBabyBearLookupRegistry (ScalarHealingGood) in
open NativeBabyBearLinearRisk (linearReferenceSources) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearDecodeBoundCiphertexts SharedOpeningFailure finalMaskMessages) in
/-- Outside the known-input mismatch event, an accepting run agrees with
the mask and final source of the packet it actually selected. -/
theorem comparisonProfiled_selectedKnownInput_agrees
    (ambient : Program (Option NativeTranscript.Transcript)) (world : World)
    (dummy profile : Digest) (returned : NativeTranscript.Transcript)
    (binding : World → NativeBabyBearKeySwitchBinding.Binding)
    (packet : (w : World) → BabyBearBoundCiphertexts 728 (binding w) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace)
    (decoded : BabyBearBoundCiphertexts 728 (binding world))
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (read : babyBearDecodeBoundCiphertexts 728 (binding world) = some decoded)
    (checked : packet world decoded = some (original, opening))
    (accepted : (run ambient world).run.1 = some returned)
    (good : ScalarHealingGood ambient world dummy)
    (noOpening : ¬ SharedOpeningFailure ambient world profile dummy) :
    let trace := comparisonProfiled_knownInputTraceOfPacket binding packet fallback
    let mask := (NativePBS.bias decoded.final) false
    let selected := original.withKnownInput mask opening fallback.fieldFuel fallback.openingFuel
    world ∉ KnownInputMismatch ambient profile dummy (trace.agrees ambient dummy) →
    comparisonProfiled_selectedInput (binding world) (packet world) fallback.fieldFuel fallback.openingFuel =
      some selected ∧
    linearReferenceSources ambient world .finalSource (Or.inr rfl) dummy (fun _ : Unit =>
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput selected.final.parameters),
        selected.final.input)) () =
        SubclaimSourceLayout.source (front := 4) (suffix := 4) (finalMaskMessages mask) := by
  intro trace mask selected noMismatch
  have agrees : trace.agrees ambient dummy world := by
    by_contra mismatch
    exact noMismatch ⟨⟨returned, accepted⟩, mismatch, good, noOpening⟩
  refine ⟨?_, ?_⟩
  · simp only [comparisonProfiled_selectedInput, read, Option.bind_some, checked, Option.map_some, selected, mask]
  · simpa only [trace, KnownInputTrace.agrees, comparisonProfiled_knownInputTraceOfPacket, read, Option.bind_some,
      checked, Option.map_some, Option.getD_some, selected, mask] using agrees

open NativeBabyBearLookupRegistry (ComparisonScalarSizes) in
/-- Recover the classifier's size certificates from the chosen schedule. -/
theorem comparisonProfiled_localScalarSizes (selected : CalibratedMonomialScheduleInput)
    (binding : NativeBabyBearKeySwitchBinding.Binding) (sizes : (selected.schedule binding).ScalarSizes) :
    (∀ source : Bool, ComparisonScalarSizes
      (withCalibratedComparisonFuel (if source then selected.right else selected.left).comparison) .helper .source) ∧
    ComparisonScalarSizes (withCalibratedComparisonFuel selected.final.comparison) .finalHelper .finalSource := by
  refine ⟨?_, ⟨sizes.final.source, sizes.final.helper⟩⟩
  intro source
  cases source
  · exact ⟨sizes.left.source, sizes.left.helper⟩
  · exact ⟨sizes.right.source, sizes.right.helper⟩

open NativeBabyBearLookupRegistry (ComparisonSchedule) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening babyBearDecodeBoundCiphertexts) in
private theorem comparisonProfiled_chosenSchedule_of_packet
    (binding : NativeBabyBearKeySwitchBinding.Binding) (fieldFuel openingFuel : ℕ)
    (packet : BabyBearBoundCiphertexts 728 binding →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (template : ComparisonSchedule) (decoded : BabyBearBoundCiphertexts 728 binding)
    (original : CalibratedMonomialScheduleInput) (opening : BabyBearKeySwitchProductOpening)
    (read : babyBearDecodeBoundCiphertexts 728 binding = some decoded)
    (checked : packet decoded = some (original, opening)) :
    boundComparisonScheduleOrReject 728 binding (comparisonProfiled_scheduleOfPacket binding fieldFuel openingFuel packet)
      template =
        (original.withKnownInput ((NativePBS.bias decoded.final) false) opening fieldFuel openingFuel).schedule binding := by
  simp only [boundComparisonScheduleOrReject, read, Option.bind_some, comparisonProfiled_scheduleOfPacket, checked,
    Option.map_some, Option.getD_some]

private theorem comparisonProfiled_failure_union
    (wrong history openings endpoint ntt products transfer linear algebra known : Set World)
    (classify : ∀ world ∈ wrong, world ∉ history → world ∉ openings → world ∉ endpoint →
      world ∉ ntt → world ∉ products → world ∉ known → world ∈ linear ∨ world ∈ algebra) :
    wrong ⊆ ((((((history ∪ openings) ∪ endpoint) ∪ ntt) ∪ products) ∪ transfer) ∪ linear) ∪ (algebra ∪ known) := by
  classical
  intro world member
  by_cases badHistory : world ∈ history
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl badHistory))))))
  by_cases badOpening : world ∈ openings
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr badOpening))))))
  by_cases badEndpoint : world ∈ endpoint
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr badEndpoint)))))
  by_cases badNtt : world ∈ ntt
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr badNtt))))
  by_cases badProducts : world ∈ products
  · exact Or.inl (Or.inl (Or.inl (Or.inr badProducts)))
  by_cases badKnown : world ∈ known
  · exact Or.inr (Or.inr badKnown)
  rcases classify world member badHistory badOpening badEndpoint badNtt badProducts badKnown with stopped | failed
  · exact Or.inl (Or.inr stopped)
  · exact Or.inr (Or.inl failed)

open NativeBabyBearLookupRegistry (ScalarHealingGood) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearDecodeBoundCiphertexts babyBearPublicAccumulatorSources babyBearPublicBlindRotations
  babyBearTranscriptOutput radixParentAfter SharedOpeningFailure babyBearBlindRotationEndpointFailure
  babyBearNttArithmeticFailure babyBearNttRootsAt babyBearKeySwitchNttTransform BabyBearMonomialArithmeticFailure
  BabyBearPbsHadamardArithmeticFailure BabyBearProductArithmeticFailure BabyBearExtractionArithmeticFailure) in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Every accepted wrong output of the checked experiment belongs to one of
the events used by the profiled work bound. -/
theorem comparisonProfiled_checkedWrongOutput_inclusion
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ) (dummy : Digest)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (switchTemplate : NativeGoldPbsSetupWire.SwitchingKey)
    (blindTemplate : NativeGoldPbsSetupWire.BinaryKey)
    (stride : ℕ) (input : NativePBS.Inputs babyBearModulus 728)
    (tables : ComparisonProfiledSetup → State → Fin 7 → AccumulatorMatrixSoundness.Table BabyBear 8 7 10)
    (accumulator : ∀ setup state (decoded : BabyBearBoundCiphertexts 728 (binding setup state)),
      BabyBearAccumulatorCall (babyBearPublicAccumulatorSources stride input decoded.final (tables setup state)))
    (monomialPacket : ComparisonProfiledSetup → State → BabyBearMonomialProductStageInput)
    (extractionPacket : ComparisonProfiledSetup → State → BabyBearExtractionStageInput)
    (candidate : (setup : ComparisonProfiledSetup) → (state : State) → BabyBearBoundCiphertexts 728 (binding setup state) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) (template : ComparisonProfiledSetup → State → CalibratedMonomialScheduleInput) :
    let setup := fun w => (run (comparisonProfiledSetup queries key) w).run.1
    let state := fun w => (run (take code (publicData (setup w)) fuel (initialise code privateData)) w).run.1
    let monomialAt := fun s st cap =>
      { monomialPacket s st with rotations := babyBearPublicBlindRotations stride input, openingFuel := cap }
    let extraction := fun s st (decoded : BabyBearBoundCiphertexts 728 (binding s st)) =>
      (extractionPacket s st).withBoundCiphertexts decoded
    let packet := fun s st decoded => comparisonProfiled_checkedPacket (binding s st)
      (comparisonPublishSwitchingKey switchTemplate s.roots) (comparisonPublishBlindKey blindTemplate s.roots)
      s.parent fallback.fieldFuel fallback.openingFuel (accumulator s st decoded)
      (monomialAt s st) (extraction s st decoded) (candidate s st decoded)
    let trace := comparisonProfiled_knownInputTraceOfPacket (fun w => binding (setup w) (state w))
      (fun w => packet (setup w) (state w)) fallback
    let construct := fun s st => comparisonProfiled_scheduleOfPacket (binding s st)
      fallback.fieldFuel fallback.openingFuel (packet s st)
    let verify := fun s st => comparisonProfiledScheduleVerifier queries s (claimed s st) (binding s st) (construct s st)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let handoff := comparisonProfiledHandoff queries key code publicData privateData fuel
    let bindingAt := fun w => binding (setup w) (state w)
    let start := fun w => (setup w).parent
    let selection := fun w => comparisonProfiled_selectedInput (bindingAt w) (packet (setup w) (state w))
      fallback.fieldFuel fallback.openingFuel
    let choose := fun (st : ComparisonProfiledSetup × State) =>
      boundComparisonScheduleOrReject 728 (binding st.1 st.2) (construct st.1 st.2)
        (withCalibratedComparisonParameters ((template st.1 st.2).schedule (binding st.1 st.2)))
    ∀ (sizes : ∀ st, (choose st).ScalarSizes)
      (parents : ∀ (check : Fin 3) w,
        let earlier := fun v => ((selection v).map
          (fun selected => comparisonProfiled_radixPrefix (bindingAt v) selected check)).getD []
        let reached := radixParentAfter earlier start w
        NativeTranscriptFraming.Framed reached ∧ reached.profile = (start w).profile),
    let checks := comparisonProfiled_radixChecks bindingAt start selection (fun w => template (setup w) (state w)) parents
    let wrong : Set World := {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some (CanonicalPBS.evaluate 8 5 stride (by decide) key input)}
    let history : Set World := {world | ¬ ScalarHealingGood ambient world dummy}
    let openings : Set World := {world | (∃ returned, (run ambient world).run.1 = some returned) ∧
      SharedOpeningFailure ambient world (start world).profile dummy}
    let endpoint : Set World := {world | world ∈ babyBearBlindRotationEndpointFailure ambient (start world).profile dummy (babyBearPublicBlindRotations stride input)}
    let ntt : Set World := {world | world ∈ babyBearNttArithmeticFailure ambient (start world).profile dummy
      (babyBearNttRootsAt dummy 3) (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val))
      babyBearKeySwitchNttTransform}
    let products := ((BabyBearMonomialArithmeticFailure ambient dummy (babyBearPublicBlindRotations stride input) ∪
      BabyBearPbsHadamardArithmeticFailure ambient dummy) ∪ BabyBearProductArithmeticFailure ambient dummy) ∪
      BabyBearExtractionArithmeticFailure ambient dummy 728
    let linear := ⋃ check : Fin 3, ⋃ position : ℕ, {world | ScalarHealingGood ambient world dummy ∧
      (checks check).StopAt ambient world dummy position}
    let known : Set World := {world | world ∈ KnownInputMismatch ambient (start world).profile dummy (trace.agrees ambient dummy)}
    let remaining := comparisonAdaptiveAlgebraFailures handoff choose sizes ambient dummy ∪ known
    wrong ⊆ ((((((history ∪ openings) ∪ endpoint) ∪ ntt) ∪ products) ∪ TransferFailure ambient) ∪ linear) ∪ remaining := by
  classical
  intro setup state monomialAt extraction packet trace construct verify ambient handoff bindingAt start selection choose sizes
    parents checks wrong history openings endpoint ntt products linear known remaining
  apply comparisonProfiled_failure_union wrong history openings endpoint ntt products (TransferFailure ambient)
    linear (comparisonAdaptiveAlgebraFailures handoff choose sizes ambient dummy) known
  intro world member badHistory badOpeningEvent badEndpoint badNtt badProducts badKnown
  obtain ⟨returned, accepted, incorrect⟩ := member
  have good : ScalarHealingGood ambient world dummy := Classical.not_not.mp badHistory
  have badOpening : ¬ SharedOpeningFailure ambient world (start world).profile dummy :=
    fun failure => badOpeningEvent ⟨⟨returned, accepted⟩, failure⟩
  obtain ⟨_, decoded, original, opening, output, read, checked, reached, included, outputWrong⟩ :=
    comparisonProfiled_wrongOutput_packet queries key code publicData privateData fuel claimed binding
      fallback.fieldFuel fallback.openingFuel packet _ world ⟨returned, accepted, incorrect⟩
  obtain ⟨selectedAt, agrees⟩ := comparisonProfiled_selectedKnownInput_agrees ambient world dummy
    (start world).profile returned bindingAt (fun w => packet (setup w) (state w)) fallback decoded original opening
    read checked accepted good badOpening badKnown
  let selected := original.withKnownInput ((NativePBS.bias decoded.final) false) opening fallback.fieldFuel fallback.openingFuel
  have atHandoff : (run handoff world).run.1 = (setup world, state world) := by
    change (run (comparisonProfiledHandoff queries key code publicData privateData fuel) world).run.1 = _
    rw [comparisonProfiledHandoff_run]
  have chosen : choose (run handoff world).run.1 = selected.schedule (bindingAt world) := by
    rw [atHandoff]
    exact comparisonProfiled_chosenSchedule_of_packet (bindingAt world) fallback.fieldFuel fallback.openingFuel
      (packet (setup world) (state world))
      (withCalibratedComparisonParameters ((template (setup world) (state world)).schedule (bindingAt world)))
      decoded original opening read checked
  obtain ⟨blindSizes, finalSizes⟩ := comparisonProfiled_localScalarSizes selected (bindingAt world)
    (chosen ▸ sizes (run handoff world).run.1)
  have classified := comparisonProfiled_classifyCheckedWrongOutput ambient queries key world dummy bindingAt
    selection (fun w => template (setup w) (state w)) start output rfl parents switchTemplate blindTemplate
    fallback.fieldFuel fallback.openingFuel stride input decoded (tables (setup world) (state world))
    (accumulator (setup world) (state world) decoded) (monomialAt (setup world) (state world))
    (extractionPacket (setup world) (state world)) (candidate (setup world) (state world) decoded) original opening
    rfl rfl (comparisonProfiledExperiment_keyLog queries key code publicData privateData fuel verify world)
    good badOpening badEndpoint badNtt (fun failed => badProducts (Or.inl (Or.inr failed)))
    (fun failed => badProducts (Or.inr failed)) blindSizes finalSizes checked selectedAt reached included agrees outputWrong
  rcases classified with ⟨check, position, stopped⟩ | algebra
  · exact Or.inl (Set.mem_iUnion.mpr ⟨check, Set.mem_iUnion.mpr ⟨position, good, stopped⟩⟩)
  · exact Or.inr (comparisonProfiled_localAlgebraFailure_charged handoff choose sizes ambient dummy world
      good (bindingAt world) selected chosen blindSizes finalSizes algebra)

open NativeBabyBearLookupRegistry (ComparisonSchedule) in
open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts BabyBearAccumulatorCall BabyBearKeySwitchProductOpening
  babyBearDecodeBoundCiphertexts) in
/-- The checked constructor and calibrated rejection template have the same
comparison parameters. -/
theorem comparisonProfiled_chosenSchedule_calibrated
    (binding : NativeBabyBearKeySwitchBinding.Binding) (start : NativeTranscript.Transcript)
    (switching : NativeGoldPbsSetupWire.SwitchingKey) (blind : NativeGoldPbsSetupWire.BinaryKey)
    (fieldFuel openingFuel : ℕ) (template : ComparisonSchedule)
    (sources : BabyBearBoundCiphertexts 728 binding → AccumulatorMatrixSoundness.Sources BabyBear 8 7 10)
    (accumulator : ∀ decoded, BabyBearAccumulatorCall (sources decoded))
    (monomialAt : ℕ → BabyBearMonomialProductStageInput)
    (extraction : BabyBearBoundCiphertexts 728 binding → BabyBearExtractionStageInput)
    (candidate : BabyBearBoundCiphertexts 728 binding →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening)) :
    let packet := fun decoded => comparisonProfiled_checkedPacket binding switching blind start fieldFuel openingFuel
      (accumulator decoded) monomialAt (extraction decoded) (candidate decoded)
    let construct := comparisonProfiled_scheduleOfPacket binding fieldFuel openingFuel packet
    comparisonScheduleHasCalibratedParameters
      (boundComparisonScheduleOrReject 728 binding construct (withCalibratedComparisonParameters template)) := by
  intro packet construct
  unfold boundComparisonScheduleOrReject
  cases selected : (babyBearDecodeBoundCiphertexts 728 binding).bind construct with
  | none =>
    exact ⟨rfl, rfl, rfl⟩
  | some schedule =>
    obtain ⟨decoded, _, made⟩ := Option.bind_eq_some_iff.mp selected
    change (packet decoded).map _ = some schedule at made
    obtain ⟨⟨original, opening⟩, checked, rfl⟩ := Option.map_eq_some_iff.mp made
    change comparisonProfiled_checkedPacket binding switching blind start fieldFuel openingFuel
      (accumulator decoded) monomialAt (extraction decoded) (candidate decoded) = some (original, opening) at checked
    unfold comparisonProfiled_checkedPacket at checked
    exact ((checkComparisonBoundRoots_guard checked).2 rfl).1

open NativeBabyBearLookupRegistry (ScalarHealingGeometry) in
open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearPublicAccumulatorSources babyBearPublicBlindRotations babyBearTranscriptOutput) in
/-- The checked profiled BabyBear verifier satisfies the classical 128-bit
work bound with calibration derived from packet checks. -/
theorem comparisonProfiled_checkedVerifier_work_128
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ) (dummy : Digest)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (switchTemplate : NativeGoldPbsSetupWire.SwitchingKey)
    (blindTemplate : NativeGoldPbsSetupWire.BinaryKey)
    (stride : ℕ) (input : NativePBS.Inputs babyBearModulus 728)
    (tables : ComparisonProfiledSetup → State → Fin 7 → AccumulatorMatrixSoundness.Table BabyBear 8 7 10)
    (accumulator : ∀ setup state (decoded : BabyBearBoundCiphertexts 728 (binding setup state)),
      BabyBearAccumulatorCall (babyBearPublicAccumulatorSources stride input decoded.final (tables setup state)))
    (monomialPacket : ComparisonProfiledSetup → State → BabyBearMonomialProductStageInput)
    (extractionPacket : ComparisonProfiledSetup → State → BabyBearExtractionStageInput)
    (candidate : (setup : ComparisonProfiledSetup) → (state : State) → BabyBearBoundCiphertexts 728 (binding setup state) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) (template : ComparisonProfiledSetup → State → CalibratedMonomialScheduleInput) :
    let setup := fun w => (run (comparisonProfiledSetup queries key) w).run.1
    let state := fun w => (run (take code (publicData (setup w)) fuel (initialise code privateData)) w).run.1
    let monomialAt := fun s st cap =>
      { monomialPacket s st with rotations := babyBearPublicBlindRotations stride input, openingFuel := cap }
    let extraction := fun s st (decoded : BabyBearBoundCiphertexts 728 (binding s st)) =>
      (extractionPacket s st).withBoundCiphertexts decoded
    let packet := fun s st decoded => comparisonProfiled_checkedPacket (binding s st)
      (comparisonPublishSwitchingKey switchTemplate s.roots) (comparisonPublishBlindKey blindTemplate s.roots)
      s.parent fallback.fieldFuel fallback.openingFuel (accumulator s st decoded)
      (monomialAt s st) (extraction s st decoded) (candidate s st decoded)
    let _trace := comparisonProfiled_knownInputTraceOfPacket (fun w => binding (setup w) (state w))
      (fun w => packet (setup w) (state w)) fallback
    let construct := fun s st => comparisonProfiled_scheduleOfPacket (binding s st)
      fallback.fieldFuel fallback.openingFuel (packet s st)
    let verify := fun s st => comparisonProfiledScheduleVerifier queries s (claimed s st) (binding s st) (construct s st)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    let _handoff := comparisonProfiledHandoff queries key code publicData privateData fuel
    let bindingAt := fun w => binding (setup w) (state w)
    let _start := fun w => (setup w).parent
    let _selection := fun w => comparisonProfiled_selectedInput (bindingAt w) (packet (setup w) (state w))
      fallback.fieldFuel fallback.openingFuel
    let _choose := fun (st : ComparisonProfiledSetup × State) =>
      boundComparisonScheduleOrReject 728 (binding st.1 st.2) (construct st.1 st.2)
        (withCalibratedComparisonParameters ((template st.1 st.2).schedule (binding st.1 st.2)))
    (2 : ENNReal)^128 * law {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some (CanonicalPBS.evaluate 8 5 stride (by decide) key input)} ≤
      ∫⁻ world, ClosedByteMachineWork.lifetimeWork code (publicData (setup world)) privateData world ∂law := by
  intro setup state monomialAt extraction packet trace construct verify ambient handoff bindingAt start selection choose
  have fixed (st : ComparisonProfiledSetup × State) : comparisonScheduleHasCalibratedParameters (choose st) :=
    comparisonProfiled_chosenSchedule_calibrated (binding st.1 st.2) st.1.parent
      (comparisonPublishSwitchingKey switchTemplate st.1.roots) (comparisonPublishBlindKey blindTemplate st.1.roots)
      fallback.fieldFuel fallback.openingFuel ((template st.1 st.2).schedule (binding st.1 st.2))
      (fun decoded => babyBearPublicAccumulatorSources stride input decoded.final (tables st.1 st.2))
      (accumulator st.1 st.2) (monomialAt st.1 st.2) (extraction st.1 st.2) (candidate st.1 st.2)
  let algebra : ComparisonAlgebraCoverage handoff choose := {
    sizes := fun st => by
      obtain ⟨left, right, final⟩ := fixed st
      apply comparisonScalarSizesOfDimensions
      · rw [left]; decide
      · rw [right]; decide
      · rw [final]; decide
    leftParams := calibratedComparisonParameters .source
    rightParams := calibratedComparisonParameters .source
    finalParams := calibratedComparisonParameters .finalSource
    fixed := fun w => fixed (run handoff w).run.1 }
  let geometry : ScalarHealingGeometry (calibratedComparisonParameters .source) :=
    ⟨.source, .helper, Or.inl rfl, Or.inl rfl, by decide, by decide⟩
  let finalGeometry : ScalarHealingGeometry (calibratedComparisonParameters .finalSource) :=
    ⟨.finalSource, .finalHelper, Or.inr rfl, Or.inr rfl, by decide, by decide⟩
  have sourceDimension : (calibratedComparisonParameters .source).dimension.val ≤ 63 := by decide
  have finalDimension : (calibratedComparisonParameters .finalSource).dimension.val ≤ 63 := by decide
  have initial (w : World) : NativeTranscriptFraming.Framed (start w) := by
    change NativeTranscriptFraming.Framed (run (comparisonProfiledSetup queries key) w).run.1.parent
    rw [comparisonProfiledSetup_run]
    exact comparisonBabyBearProfileParent_framed queries _
  have parents := fun (check : Fin 3) w => (comparisonProfiled_checkedKnownInputTrace_valid bindingAt start
    (fun v => comparisonPublishSwitchingKey switchTemplate (setup v).roots)
    (fun v => comparisonPublishBlindKey blindTemplate (setup v).roots)
    (fun v decoded => babyBearPublicAccumulatorSources stride input decoded.final (tables (setup v) (state v)))
    (fun v => accumulator (setup v) (state v)) (fun v => monomialAt (setup v) (state v))
    (fun v => extraction (setup v) (state v)) (fun v => candidate (setup v) (state v))
    fallback w (initial w)).2.2 check
  let checks := comparisonProfiled_radixChecks bindingAt start selection (fun w => template (setup w) (state w)) parents
  have budgets := fun w => comparisonProfiled_checkedVerifierBudgets queries key (claimed (setup w) (state w))
    (bindingAt w) (comparisonPublishSwitchingKey switchTemplate (setup w).roots)
    (comparisonPublishBlindKey blindTemplate (setup w).roots) fallback.fieldFuel fallback.openingFuel w
    (fun decoded => babyBearPublicAccumulatorSources stride input decoded.final (tables (setup w) (state w)))
    (accumulator (setup w) (state w)) (monomialAt (setup w) (state w)) (extraction (setup w) (state w))
    (candidate (setup w) (state w))
  have known := comparisonProfiled_checkedKnownInputCharge queries key code publicData privateData fuel dummy
    claimed binding switchTemplate blindTemplate
    (fun s st decoded => babyBearPublicAccumulatorSources stride input decoded.final (tables s st))
    accumulator monomialAt extraction candidate fallback
  have classified := comparisonProfiled_checkedWrongOutput_inclusion queries key code publicData privateData fuel dummy
    claimed binding switchTemplate blindTemplate stride input tables accumulator monomialPacket extractionPacket candidate
    fallback template algebra.sizes parents
  apply comparisonProfiled_work_128_of_schedule_classification queries key code publicData privateData fuel verify
    dummy (babyBearPublicBlindRotations stride input) (CanonicalPBS.evaluate 8 5 stride (by decide) key input)
    choose algebra geometry geometry finalGeometry ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    sourceDimension sourceDimension finalDimension
    0 (by decide) trace checks (comparisonBabyBearProfile_idInput_length_le queries)
  · intro w
    obtain ⟨obs, opened, batches, ⟨_, reciprocal⟩, _, _⟩ := budgets w
    exact ⟨obs, reciprocal.weaken (by decide : 2 ^ 18 ≤ 2 ^ 23), opened, batches⟩
  · intro w
    exact (budgets w).2.2.2
  · exact known
  · exact classified

open NativeBabyBearRadixProgram (babyBearTranscriptOutput) in
/-- The public canonical extractor succeeds on exactly the transcripts
whose output decodes to the canonical public evaluation. -/
theorem comparisonProfiled_extractedOutput_iff
    (stride : ℕ)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (input : NativePBS.Inputs babyBearModulus 728) (returned : NativeTranscript.Transcript) :
    (∃ output trace, babyBearTranscriptOutput 728 returned = some output ∧
      CanonicalPBSApplicationKnowledge.extract 8 5 stride (by decide) key input output = some trace ∧
      CanonicalPBS.Relation 8 5 stride (by decide) key input output trace) ↔
    babyBearTranscriptOutput 728 returned = some (CanonicalPBS.evaluate 8 5 stride (by decide) key input) := by
  constructor
  · rintro ⟨output, trace, decoded, extracted, valid⟩
    have correct := (CanonicalPBSApplicationKnowledge.succeeds_iff 8 5 stride (by decide) key input output).mp
      ⟨trace, extracted, valid⟩
    exact decoded.trans (congrArg some correct.symm)
  · intro decoded
    obtain ⟨trace, extracted, valid⟩ :=
      (CanonicalPBSApplicationKnowledge.succeeds_iff 8 5 stride (by decide) key input
        (CanonicalPBS.evaluate 8 5 stride (by decide) key input)).mpr rfl
    exact ⟨_, trace, decoded, extracted, valid⟩

open NativeBabyBearRadixProgram (BabyBearAccumulatorCall BabyBearBoundCiphertexts BabyBearKeySwitchProductOpening
  babyBearPublicAccumulatorSources babyBearPublicBlindRotations babyBearTranscriptOutput) in
/-- The checked BabyBear experiment charges failure to recover a valid
canonical application trace at the same 128-bit rate as wrong output. -/
theorem comparisonProfiled_checkedVerifier_applicationKnowledge_work_128
    (queries : Fin 4 → Usize)
    (key : NativePBS.PublicKey babyBearModulus 1024 728 4 (canonicalRadixDigitCount 5 (by decide)))
    (code : List Instruction) (publicData : ComparisonProfiledSetup → Input)
    (privateData : Tape → Input) (fuel : ℕ) (dummy : Digest)
    (claimed : ComparisonProfiledSetup → State → Digest)
    (binding : ComparisonProfiledSetup → State → NativeBabyBearKeySwitchBinding.Binding)
    (switchTemplate : NativeGoldPbsSetupWire.SwitchingKey)
    (blindTemplate : NativeGoldPbsSetupWire.BinaryKey)
    (stride : ℕ) (input : NativePBS.Inputs babyBearModulus 728)
    (tables : ComparisonProfiledSetup → State → Fin 7 → AccumulatorMatrixSoundness.Table BabyBear 8 7 10)
    (accumulator : ∀ setup state (decoded : BabyBearBoundCiphertexts 728 (binding setup state)),
      BabyBearAccumulatorCall (babyBearPublicAccumulatorSources stride input decoded.final (tables setup state)))
    (monomialPacket : ComparisonProfiledSetup → State → BabyBearMonomialProductStageInput)
    (extractionPacket : ComparisonProfiledSetup → State → BabyBearExtractionStageInput)
    (candidate : (setup : ComparisonProfiledSetup) → (state : State) → BabyBearBoundCiphertexts 728 (binding setup state) →
      Option (CalibratedMonomialScheduleInput × BabyBearKeySwitchProductOpening))
    (fallback : KnownInputTrace) (template : ComparisonProfiledSetup → State → CalibratedMonomialScheduleInput) :
    let setup := fun w => (run (comparisonProfiledSetup queries key) w).run.1
    let monomialAt := fun s st cap =>
      { monomialPacket s st with rotations := babyBearPublicBlindRotations stride input, openingFuel := cap }
    let extraction := fun s st (decoded : BabyBearBoundCiphertexts 728 (binding s st)) =>
      (extractionPacket s st).withBoundCiphertexts decoded
    let packet := fun s st decoded => comparisonProfiled_checkedPacket (binding s st)
      (comparisonPublishSwitchingKey switchTemplate s.roots) (comparisonPublishBlindKey blindTemplate s.roots)
      s.parent fallback.fieldFuel fallback.openingFuel (accumulator s st decoded)
      (monomialAt s st) (extraction s st decoded) (candidate s st decoded)
    let construct := fun s st => comparisonProfiled_scheduleOfPacket (binding s st)
      fallback.fieldFuel fallback.openingFuel (packet s st)
    let verify := fun s st => comparisonProfiledScheduleVerifier queries s (claimed s st) (binding s st) (construct s st)
    let ambient := comparisonProfiledExperiment queries key code publicData privateData fuel verify
    (2 : ENNReal)^128 * law {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      ¬ ∃ output trace, babyBearTranscriptOutput 728 returned = some output ∧
        CanonicalPBSApplicationKnowledge.extract 8 5 stride (by decide) key input output = some trace ∧
        CanonicalPBS.Relation 8 5 stride (by decide) key input output trace} ≤
      ∫⁻ world, ClosedByteMachineWork.lifetimeWork code (publicData (setup world)) privateData world ∂law := by
  simp only [comparisonProfiled_extractedOutput_iff]
  exact comparisonProfiled_checkedVerifier_work_128 queries key code publicData privateData fuel dummy claimed
    binding switchTemplate blindTemplate stride input tables accumulator monomialPacket extractionPacket candidate
    fallback template

end FormalProof4FHE.HasteBoots.NativeBabyBearProfiledSoundness
