module

public import FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
import all FormalProof4FHE.HasteBoots.NativeBabyBearLinearRisk
import all FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearRadixParameters

open NativeFields (BabyBear)
open NativeBabyBearLinearRisk
open NativeBabyBearLookupRegistry (Source Invocation hashSources)
open NativeBabyBearColumnChecks (BatchParameters RawQuery)
open NativeBabyBearSingleOpening (HelperOpening Responses verifyFromParametersTranscript verifyHelperLoop
  verifyFromParameters verifyFromParametersTranscript_run verifyFromParametersTranscript_extends queryBytes responsesCodec)
open NativeBabyBearColumnAuthentication (Column Row)
open NativeBabyBearLookupPrelude (Request)
open NativeBabyBearRadixProgram (comparisonRequests)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- The input, digit and borrow commitments each use their own PCS parameters. -/
structure Parameters where
  input : BatchParameters
  digits : BatchParameters
  borrows : BatchParameters

def Parameters.atSlot (parameters : Parameters) (digitCount slot : ℕ) : BatchParameters :=
  if slot = 0 then parameters.input
  else if slot ≤ digitCount then parameters.digits
  else parameters.borrows

def verifyOpenings (fuel : ℕ) (query : RawQuery) :
    List (BatchParameters × HelperOpening) → Transcript → Program (Option Transcript)
  | [], parent => .pure (some parent)
  | (parameters, item) :: rest, parent =>
    bind (verifyFromParametersTranscript parameters fuel query item.claim item.responses parent item.root item.columns)
      fun result => match result with
        | none => .pure none
        | some next => verifyOpenings fuel query rest next

/-- Each slot of an accepting run has an accepted single opening at a framed
transcript, with its complete observation log included in the run. -/
theorem verifyOpenings_call (fuel : ℕ) (query : RawQuery)
    (items : List (BatchParameters × HelperOpening)) (parent : Transcript) (world : World) (next : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ item ∈ items, (queryBytes item.2.root query item.2.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.2.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyOpenings fuel query items parent) world).run.1 = some next)
    (ordinal : Fin items.length) :
    let item := items.get ordinal
    ∃ (before after : Transcript),
      NativeTranscriptExtension.Extends parent before ∧ NativeTranscriptFraming.Framed before ∧
      (run (verifyFromParametersTranscript item.1 fuel query item.2.claim item.2.responses before
        item.2.root item.2.columns) world).run.1 = some after ∧
      (run (verifyFromParameters item.1 fuel query item.2.claim item.2.responses before
        item.2.root item.2.columns) world).run.1 = true ∧
      (run (verifyFromParameters item.1 fuel query item.2.claim item.2.responses before
        item.2.root item.2.columns) world).run.2.Sublist
        (run (verifyOpenings fuel query items parent) world).run.2 := by
  induction items generalizing parent with
  | nil => exact Fin.elim0 ordinal
  | cons item rest ih =>
    rcases item with ⟨parameters, opening⟩
    let item := (parameters, opening)
    let first := verifyFromParametersTranscript item.1 fuel query item.2.claim item.2.responses parent item.2.root item.2.columns
    have execution :
        (run (verifyOpenings fuel query (item :: rest) parent) world).run =
          ((run (match (run first world).run.1 with
            | none => .pure none
            | some current => verifyOpenings fuel query rest current) world).run.1,
           (run first world).run.2 ++ (run (match (run first world).run.1 with
            | none => .pure none
            | some current => verifyOpenings fuel query rest current) world).run.2) := by
      rw [verifyOpenings, OracleProgram.run_bind, ObservationReplay.run_bind]
    rw [execution] at accepted ⊢
    cases returned : (run first world).run.1 with
    | none =>
      rw [returned] at accepted
      contradiction
    | some current =>
      rw [returned] at accepted
      refine Fin.cases ?_ (fun index => ?_) ordinal
      · have original := verifyFromParametersTranscript_run item.1 fuel query item.2.claim item.2.responses
          parent item.2.root item.2.columns world
        change (run (verifyFromParameters item.1 fuel query item.2.claim item.2.responses parent item.2.root item.2.columns)
          world).run = ((run first world).run.1.isSome, (run first world).run.2) at original
        have checked : (run (verifyFromParameters item.1 fuel query item.2.claim item.2.responses
            parent item.2.root item.2.columns) world).run.1 = true := by
          rw [original, returned]
          rfl
        have logged : (run (verifyFromParameters item.1 fuel query item.2.claim item.2.responses
            parent item.2.root item.2.columns) world).run.2.Sublist
            ((run first world).run.2 ++ (run (verifyOpenings fuel query rest current) world).run.2) := by
          rw [original]
          exact List.sublist_append_left _ _
        exact ⟨parent, current, NativeTranscriptExtension.Extends.refl _, framed, returned, checked, logged⟩
      · obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
        have extended := verifyFromParametersTranscript_extends item.1 fuel query item.2.claim item.2.responses
          parent item.2.root item.2.columns world current queryFit responseFit returned
        obtain ⟨before, after, later, framedBefore, result, success, logged⟩ :=
          ih current (NativeTranscriptFraming.of_extension framed extended)
            (fun found member => fits found (List.mem_cons_of_mem _ member)) accepted index
        exact ⟨before, after, extended.trans later, framedBefore, result, success,
          logged.trans (List.sublist_append_right _ _)⟩

open NativeBrakedownCalibration (Role left roleVariables message) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure) in
/-- A wrong claim in an accepting opening loop produces a priced single-opening
event using the geometry and parameters of the faulty slot. -/
theorem verifyOpenings_failure {A : Type} (program : Program A) (world : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fuel : ℕ) (dummy : NativeRootMessage.Digest) {n : ℕ}
    (roots : Fin n → NativeCanonicalLookupWire.Source) (factor : Fin n)
    (settings : Fin n → BatchParameters)
    (query : PackedSumcheckSubclaim.Query BabyBear 8
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)))
    (values : Fin n → Fin 8 → BabyBear)
    (responses : Fin n → NativeBabyBearSingleOpening.Responses)
    (columns : Fin n → List NativeBabyBearColumnAuthentication.Column)
    (parent returned : Transcript)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description (settings factor) =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : (settings factor).width.val = 8)
    (leftEq : (settings factor).leftVariables.val = left .babyBear role)
    (blocksEq : (settings factor).code.messageBlocks.val = message .babyBear role)
    (power : (settings factor).code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ (settings factor).queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (lengthFits : left .babyBear role + (roleVariables .babyBear role - left .babyBear role) < 2 ^ 64) :
    let native := linearRawQuery query lengthFits
    let items := List.ofFn fun i => (settings i,
      (⟨(roots i).2, linearRawClaim (values i), responses i, columns i⟩ : HelperOpening))
    let opening := verifyOpenings fuel native items parent
    (∀ i, (queryBytes (roots i).2 native (linearRawClaim (values i))).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode (responses i)).length < TranscriptFrame.lengthLimit) →
    (run opening world).run.1 = some returned →
    (run opening world).run.2.Sublist (run program world).run.2 →
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    values factor ≠ query.fold (linearReferenceSources program world role isSource dummy roots factor) →
    HelperOpeningFailure program world parent.profile dummy := by
  intro native items opening fits accepted included safe wrong

  have itemFits : ∀ item ∈ items, (queryBytes item.2.root native item.2.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.2.responses).length < TranscriptFrame.lengthLimit := by
    intro item member
    change item ∈ List.ofFn _ at member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact fits i
  have length : items.length = n := List.length_ofFn
  let ordinal : Fin items.length := Fin.cast length.symm factor
  obtain ⟨before, after, extension, beforeFramed, _, verified, observed⟩ :=
    verifyOpenings_call fuel native items parent world returned
      framed itemFits accepted ordinal
  have item : items.get ordinal =
      (settings factor, ⟨(roots factor).2, linearRawClaim (values factor), responses factor, columns factor⟩) := by
    change (List.ofFn _)[ordinal.val] = _
    rw [List.getElem_ofFn]
    rfl
  rw [item] at verified observed
  obtain ⟨_, _, _, profile⟩ := extension
  rw [← profile]
  exact linearReferenceOpening_failure program world (settings factor) role isSource fuel dummy roots factor query
    (values factor) (responses factor) before (columns factor) built widthEq leftEq blocksEq power quota beforeFramed lengthFits
    (fits factor).1 (fits factor).2 verified (observed.trans included) safe wrong

private theorem verifyOpenings_uniform (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (items : List HelperOpening) (parent : Transcript) :
    verifyOpenings fuel query (items.map fun item => (parameters, item)) parent =
      verifyHelperLoop parameters fuel query items parent := by
  induction items generalizing parent with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, verifyOpenings, verifyHelperLoop, ih]
    rfl

private theorem verifyOpenings_ofFn_uniform (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) {n : ℕ} (item : Fin n → HelperOpening) (parent : Transcript) :
    verifyOpenings fuel query (List.ofFn fun i => (parameters, item i)) parent =
      verifyHelperLoop parameters fuel query (List.ofFn item) parent := by
  rw [show (fun i => (parameters, item i)) = (fun opening => (parameters, opening)) ∘ item from rfl,
    ← List.map_ofFn, verifyOpenings_uniform]

/-- Run the bound linear query and open the ordered claims with the parameters
assigned to each slot. -/
def verifyLinearSlots (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64)
    (parent : Transcript) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (parameters : Fin roots.val.length → BatchParameters)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → Responses)
    (columns : Fin roots.val.length → List Column) : Program (Option Transcript) :=
  bind (sampleLinear fieldFuel (by decide) count (bindLinearParent parent (linearBinding roots relations))) fun sampled =>
    match sampled with
    | none => .pure none
    | some (query, next) =>
      if PackedLinear.check (relations.val.map Subtype.val) values then
        verifyOpenings openingFuel (linearRawQuery query countFits)
          (List.ofFn fun i => (parameters i,
            ⟨(roots.val.get i).2, linearRawClaim (values i), responses i, columns i⟩)) next
      else .pure none

/-- Acceptance exposes the sampled linear query, the checked relation, and the ordered opening log. -/
theorem verifyLinearSlots_accepted {A : Type} (program : Program A) (world : World)
    (fieldFuel openingFuel count : ℕ) (countFits : count < 2 ^ 64)
    (parent returned : Transcript) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (parameters : Fin roots.val.length → BatchParameters)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column)
    (accepted : (run (verifyLinearSlots fieldFuel openingFuel count countFits parent roots relations parameters
      values responses columns) world).run.1 = some returned)
    (included : (run (verifyLinearSlots fieldFuel openingFuel count countFits parent roots relations parameters
      values responses columns) world).run.2.Sublist (run program world).run.2) :
    let sampler := sampleLinear fieldFuel (by decide) count (bindLinearParent parent (linearBinding roots relations))
    ∃ query next,
      (run sampler world).run.1 = some (query, next) ∧
      (run sampler world).run.2.Sublist (run program world).run.2 ∧
      PackedLinear.check (relations.val.map Subtype.val) values = true ∧
      let openings := verifyOpenings openingFuel (linearRawQuery query countFits)
        (List.ofFn fun i => (parameters i,
          ⟨(roots.val.get i).2, linearRawClaim (values i), responses i, columns i⟩)) next
      (run openings world).run.1 = some returned ∧
      (run openings world).run.2.Sublist (run program world).run.2 := by
  intro sampler
  have sampleLog : (run sampler world).run.2.Sublist (run program world).run.2 := by
    rw [verifyLinearSlots, OracleProgram.run_bind, ObservationReplay.run_bind] at included
    exact (List.sublist_append_left _ _).trans included
  rw [verifyLinearSlots, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted included
  change (run (match (run sampler world).run.1 with
    | none => .pure none
    | some (query, next) => if PackedLinear.check (relations.val.map Subtype.val) values then
      verifyOpenings openingFuel (linearRawQuery query countFits)
        (List.ofFn fun i => (parameters i,
          ⟨(roots.val.get i).2, linearRawClaim (values i), responses i, columns i⟩)) next else .pure none) world).run.1 =
    some returned at accepted
  cases sampled : (run sampler world).run.1 with
  | none =>
    rw [sampled] at accepted
    contradiction
  | some pair =>
    obtain ⟨query, next⟩ := pair
    rw [sampled] at accepted
    by_cases checked : PackedLinear.check (relations.val.map Subtype.val) values = true
    · simp only [checked, ite_true] at accepted
      change (run sampler world).run.2 ++ (run (match (run sampler world).run.1 with
        | none => .pure none
        | some (query, next) => if PackedLinear.check (relations.val.map Subtype.val) values then
          verifyOpenings openingFuel (linearRawQuery query countFits)
            (List.ofFn fun i => (parameters i,
          ⟨(roots.val.get i).2, linearRawClaim (values i), responses i, columns i⟩)) next else .pure none) world).run.2 |>.Sublist
          (run program world).run.2 at included
      rw [sampled] at included
      simp only [checked, ite_true] at included
      exact ⟨query, next, rfl, sampleLog, checked, accepted, (List.sublist_append_right _ _).trans included⟩
    · simp only [checked] at accepted
      contradiction

open NativeBrakedownCalibration (Role left roleVariables message) in
open NativeBabyBearLookupTerminal (HelperOpeningFailure) in
/-- A false linear relation accepted with slot-specific parameters yields
either an incorrect opening or a reached first-zero stop. -/
theorem verifyLinearSlots_failure {A : Type} (program : Program A) (world : World)
    (role : Role) (isSource : role = .source ∨ role = .finalSource)
    (fieldFuel openingFuel : ℕ) (dummy : NativeRootMessage.Digest)
    (parent returned : Transcript) (roots : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : LinearRelations roots.val.length)
    (settings : Fin roots.val.length → BatchParameters)
    (values : Fin roots.val.length → Fin 8 → BabyBear)
    (responses : Fin roots.val.length → NativeBabyBearSingleOpening.Responses)
    (columns : Fin roots.val.length → List NativeBabyBearColumnAuthentication.Column)
    (built : ∀ i, NativeBrakedownParameters.build NativeGoldBlockCode.description (settings i) =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : ∀ i, (settings i).width.val = 8)
    (leftEq : ∀ i, (settings i).leftVariables.val = left .babyBear role)
    (blocksEq : ∀ i, (settings i).code.messageBlocks.val = message .babyBear role)
    (power : ∀ i, (settings i).code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : ∀ i, 544 ≤ (settings i).queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (bindingFits : (NativeBabyBearLinearMessage.codec.encode (linearBinding roots relations)).length < TranscriptFrame.lengthLimit) :
    let count := left .babyBear role + (roleVariables .babyBear role - left .babyBear role)
    ∀ countFits : count < 2 ^ 64,
    let verifier := verifyLinearSlots fieldFuel openingFuel count countFits parent roots relations settings values responses columns
    (run verifier world).run.1 = some returned →
    (run verifier world).run.2.Sublist (run program world).run.2 →
    (∀ (query : PackedSumcheckSubclaim.Query BabyBear 8 count) (i : Fin roots.val.length),
      (NativeBabyBearSingleOpening.queryBytes (roots.val.get i).2 (linearRawQuery query countFits)
        (linearRawClaim (values i))).length < TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode (responses i)).length < TranscriptFrame.lengthLimit) →
    ¬ ProgramReceiptCoverage.Bad program world →
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    ¬ PackedLinear.Holds (relations.val.map Subtype.val) (linearReferenceSources program world role isSource dummy roots.val.get) →
    HelperOpeningFailure program world parent.profile dummy ∨
      ∃ position, Nonempty (ReachedLinearStop program world position fieldFuel count (by decide)
        (bindLinearParent parent (linearBinding roots relations)) (relations.val.map Subtype.val)
        (linearReferenceSources program world role isSource dummy roots.val.get)) := by
  intro count countFits verifier accepted included fits receiptSafe rootSafe wrong
  obtain ⟨query, next, sampled, sampleLog, checked, opened, openingLog⟩ :=
    verifyLinearSlots_accepted program world fieldFuel openingFuel count countFits parent returned roots
      relations settings values responses columns accepted included
  rcases boundLinear_wrong_opening_or_reached program world dummy fieldFuel (by decide) role isSource parent next
    (linearBinding roots relations) framed bindingFits (relations.val.map Subtype.val) query sampled sampleLog
    values checked wrong receiptSafe with ⟨factor, falseValue⟩ | stopped
  · apply Or.inl
    have extension := sampleLinear_returned_extends fieldFuel (by decide) count
      (bindLinearParent parent (linearBinding roots relations)) world query next sampled
    have nextFramed := NativeTranscriptFraming.of_extension
      (bindLinearParent_framed parent (linearBinding roots relations) framed bindingFits) extension
    have boundExtension := NativeTranscriptExtension.absorb parent 1 NativeBabyBearLinearMessage.label
      (NativeBabyBearLinearMessage.codec.encode (linearBinding roots relations)) (by
        refine ⟨?_, bindingFits⟩
        change NativeBabyBearLinearMessage.label.length < TranscriptFrame.lengthLimit
        decide +kernel)
    obtain ⟨_, _, _, profile⟩ := boundExtension.trans extension
    rw [← profile]
    exact verifyOpenings_failure program world role isSource openingFuel dummy roots.val.get factor settings
      query values responses columns next returned (built factor) (widthEq factor) (leftEq factor)
      (blocksEq factor) (power factor) (quota factor) nextFramed
      countFits (fits query) opened openingLog rootSafe falseValue
  · exact Or.inr stopped

/-- Hash and open the source, digit, and borrow commitments with their respective
parameters. The ordered roots and radix relation packet determine the linear query. -/
def linearPrefix (parameters : Parameters) (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8)
    (positive : 0 < bits) (count fieldFuel openingFuel : ℕ) (countFits : count < 2 ^ 64)
    (parent : Transcript) (input : Digest) (digits borrows : List Digest)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List Column) :
    Program (Option Transcript) :=
  bind (hashSources [⟨parameters.input, input⟩]) fun inputKeys =>
    match inputKeys with
    | [key] =>
      bind (hashSources (digits.map fun root => ⟨parameters.digits, root⟩)) fun digitKeys =>
        bind (hashSources (borrows.map fun root => ⟨parameters.borrows, root⟩)) fun borrowKeys =>
          let digitCount := canonicalRadixDigitCount bits positive
          let checked := CanonicalRadixLayout.checked digitCount key digitKeys borrowKeys
          if checked.isSome then
            let layout := checked.getD (CanonicalRadixLayout.inactive digitCount key)
            have small : digitCount ≤ 7 := by
              have cap := canonicalRadixLinearRoots_le bits calibrated positive
              dsimp [digitCount]
              omega
            let roots := layout.roots small
            let relations := layout.relations small (2 ^ bits)
            let slot := Fin.cast (layout.roots_length small)
            verifyLinearSlots fieldFuel openingFuel count countFits parent roots relations
              (fun i => parameters.atSlot digitCount i.val) (values ∘ slot) (responses ∘ slot) (columns ∘ slot)
          else .pure none
    | _ => .pure none

/-- A reached prefix has the canonical root counts and contains the linear
verifier run with the three authenticated contexts in wire order. -/
theorem linearPrefix_accepted (parameters : Parameters) (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8)
    (positive : 0 < bits) (count fieldFuel openingFuel : ℕ) (countFits : count < 2 ^ 64)
    (parent : Transcript) (input : Digest) (digits borrows : List Digest)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List Column)
    (world : World) (returned : Transcript)
    (accepted : (run (linearPrefix parameters bits calibrated positive count fieldFuel openingFuel countFits
      parent input digits borrows values responses columns) world).run.1 = some returned) :
    let source := fun (pp : BatchParameters) (root : Digest) =>
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput pp), root)
    let digitCount := canonicalRadixDigitCount bits positive
    ∃ (digitSize : digits.length = digitCount) (borrowSize : borrows.length = digitCount + 1)
      (small : digitCount ≤ 7),
      let layout : CanonicalRadixLayout digitCount :=
        ⟨source parameters.input input, digits.map (source parameters.digits),
          borrows.map (source parameters.borrows), by simpa only [List.length_map] using digitSize,
          by simpa only [List.length_map] using borrowSize⟩
      let slot := Fin.cast (layout.roots_length small)
      let verifier := verifyLinearSlots fieldFuel openingFuel count countFits parent
        (layout.roots small) (layout.relations small (2 ^ bits))
        (fun i => parameters.atSlot digitCount i.val) (values ∘ slot) (responses ∘ slot) (columns ∘ slot)
      (run verifier world).run.1 = some returned ∧
        (run verifier world).run.2.Sublist
          (run (linearPrefix parameters bits calibrated positive count fieldFuel openingFuel countFits
            parent input digits borrows values responses columns) world).run.2 := by
  intro source digitCount
  have singleton := NativeBabyBearLookupRegistry.hashSources_uniform parameters.input [input] world
  change (run (hashSources [⟨parameters.input, input⟩]) world).run.1 =
    [source parameters.input input] at singleton
  have digitKeys := NativeBabyBearLookupRegistry.hashSources_uniform parameters.digits digits world
  have borrowKeys := NativeBabyBearLookupRegistry.hashSources_uniform parameters.borrows borrows world
  unfold linearPrefix at accepted ⊢
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, singleton] at accepted
  simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  rw [digitKeys, borrowKeys] at accepted
  by_cases digitSize : digits.length = canonicalRadixDigitCount bits positive
  · by_cases borrowSize : borrows.length = canonicalRadixDigitCount bits positive + 1
    · have small : digitCount ≤ 7 := by
        have cap := canonicalRadixLinearRoots_le bits calibrated positive
        dsimp [digitCount]
        omega
      let layout : CanonicalRadixLayout (canonicalRadixDigitCount bits positive) :=
        ⟨source parameters.input input, digits.map (source parameters.digits),
          borrows.map (source parameters.borrows), by simpa only [List.length_map] using digitSize,
          by simpa only [List.length_map] using borrowSize⟩
      have checked : CanonicalRadixLayout.checked (canonicalRadixDigitCount bits positive)
          (source parameters.input input) (digits.map (source parameters.digits))
          (borrows.map (source parameters.borrows)) = some layout := by
        simp only [CanonicalRadixLayout.checked, List.length_map, dite_eq_left digitSize, dite_eq_left borrowSize]
        rfl
      refine ⟨digitSize, borrowSize, small, ?_, ?_⟩
      · rw [checked] at accepted
        exact accepted
      · dsimp only
        rw [OracleProgram.run_bind, ObservationReplay.run_bind, singleton]
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
        rw [digitKeys, borrowKeys]
        rw [checked]
        exact (List.sublist_append_right _ _).trans
          ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
    · simp only [CanonicalRadixLayout.checked, List.length_map, dite_eq_left digitSize,
        dite_eq_right borrowSize] at accepted
      contradiction
  · simp only [CanonicalRadixLayout.checked, List.length_map, dite_eq_right digitSize] at accepted
    contradiction

theorem linearPrefix_uniform (parameters : BatchParameters) (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8)
    (positive : 0 < bits) (count fieldFuel openingFuel : ℕ) (countFits : count < 2 ^ 64)
    (parent : Transcript) (input : Digest) (digits borrows : List Digest)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List Column) :
    linearPrefix ⟨parameters, parameters, parameters⟩ bits calibrated positive count fieldFuel openingFuel countFits
      parent input digits borrows values responses columns =
    NativeBabyBearRadixProgram.linearPrefix parameters bits calibrated positive count fieldFuel openingFuel countFits
      parent input digits borrows values responses columns := by
  have sameSlot (size i : ℕ) : (Parameters.mk parameters parameters parameters).atSlot size i = parameters := by
    simp [Parameters.atSlot]
  simp only [linearPrefix, NativeBabyBearRadixProgram.linearPrefix, verifyCanonicalRadixLinear,
    verifyLinearSlots, verifyLinear, sameSlot, linearOpeningItems, Function.comp_apply, verifyOpenings_ofFn_uniform]
  rfl

/-- The comparison registry contains digit commitments followed by borrow commitments. -/
def scheduledComparison (parameters : Parameters) (digits borrows : List Digest)
    (registryFits : (digits ++ borrows).length < 2 ^ 64) (requests : NativePrefixCodec.Vector Request)
    (comparison : Invocation)
    (flatFits : (NativeBabyBearLookupChild.multiplicities requests).length < 2 ^ 64) : Invocation :=
  { comparison with
    registry := ⟨(digits.map fun root => ⟨parameters.digits, root⟩) ++
      (borrows.map fun root => ⟨parameters.borrows, root⟩),
      by simpa only [List.length_append, List.length_map] using registryFits⟩
    data := { comparison.data with requests := requests, flatFits := flatFits } }

theorem scheduledComparison_uniform (parameters : BatchParameters) (digits borrows : List Digest)
    (registryFits : (digits ++ borrows).length < 2 ^ 64) (requests : NativePrefixCodec.Vector Request)
    (comparison : Invocation)
    (flatFits : (NativeBabyBearLookupChild.multiplicities requests).length < 2 ^ 64) :
    scheduledComparison ⟨parameters, parameters, parameters⟩ digits borrows registryFits requests comparison flatFits =
      NativeBabyBearRadixProgram.scheduledComparison parameters digits borrows registryFits requests comparison flatFits := by
  simp only [scheduledComparison, NativeBabyBearRadixProgram.scheduledComparison, List.map_append]

/-- Execute the radix linear check and then the comparison at the reached transcript. -/
def program (parameters : Parameters) (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8)
    (positive : 0 < bits) (logicalLength : Usize) (repetitions count fieldFuel openingFuel : ℕ)
    (countFits : count < 2 ^ 64) (parent : Transcript) (input : Digest) (digits borrows : List Digest)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List Column)
    (multiplicities : Fin (canonicalRadixDigitCount bits positive) → Row) (comparison : Invocation)
    (flatFits : (NativeBabyBearLookupChild.multiplicities
      (comparisonRequests bits calibrated positive logicalLength repetitions multiplicities)).length < 2 ^ 64)
    (registryFits : (digits ++ borrows).length < 2 ^ 64) : Program (Option Transcript) :=
  let call := scheduledComparison parameters digits borrows registryFits
    (comparisonRequests bits calibrated positive logicalLength repetitions multiplicities) comparison flatFits
  bind (linearPrefix parameters bits calibrated positive count fieldFuel openingFuel countFits
    parent input digits borrows values responses columns) fun result =>
      result.elim (.pure none) fun next => ({call with parent := next} : Invocation).program

theorem program_uniform (parameters : BatchParameters) (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8)
    (positive : 0 < bits) (logicalLength : Usize) (repetitions count fieldFuel openingFuel : ℕ)
    (countFits : count < 2 ^ 64) (parent : Transcript) (input : Digest) (digits borrows : List Digest)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) → List Column)
    (multiplicities : Fin (canonicalRadixDigitCount bits positive) → Row) (comparison : Invocation)
    (flatFits : (NativeBabyBearLookupChild.multiplicities
      (comparisonRequests bits calibrated positive logicalLength repetitions multiplicities)).length < 2 ^ 64)
    (registryFits : (digits ++ borrows).length < 2 ^ 64) :
    program ⟨parameters, parameters, parameters⟩ bits calibrated positive logicalLength repetitions count fieldFuel
      openingFuel countFits parent input digits borrows values responses columns multiplicities comparison flatFits
      registryFits =
    NativeBabyBearRadixProgram.program parameters bits calibrated positive logicalLength repetitions count fieldFuel
      openingFuel countFits parent input digits borrows values responses columns multiplicities comparison flatFits := by
  simp only [program, linearPrefix_uniform, scheduledComparison_uniform]
  exact (NativeBabyBearRadixProgram.program_eq_scheduledComparison parameters bits calibrated positive logicalLength
    repetitions count fieldFuel openingFuel countFits parent input digits borrows values responses columns
    multiplicities comparison flatFits registryFits).symm

end

end FormalProof4FHE.HasteBoots.NativeBabyBearRadixParameters
