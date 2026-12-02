module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAmbientSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionZeroFrames
@[expose] public section

/-! Deterministic preparation for charging `AlgebraicResidual` of the
calibrated native Goldilocks PBS verifier. The residual is split into its
three named ZeroCheck events, and the equality stream of an accepted
extraction is located in any ambient (attacker) program: its first positive
read exists in the ambient history, its input retains every source key
mentioned by the parent transcript, and a missed slice is an event of the
original base-field collector on that stream.

Claimed: these deterministic facts only. Not claimed: any probability or work
bound, or anything about the first-round hiding and tail-round root events
beyond naming them. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicExposure
open ConstructedGoldPbsAmbientSplit (View candidate AlgebraicResidual)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

/-- The equality stream of an accepted extraction is first read at a located
position of every program whose history contains the verifier's observations.
Its input retains the source keys mentioned by the parent transcript, and a
missed slice is an event of the original collector on that stream. -/
theorem ambient {Memory A : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (outer : Program A)
    (observed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20) :
    let native := nativeContext ctx prior reached
    ∃ draw points, ∃ _ : NativeGoldSingleEqualityData.Facts world native.parent (shape native) work.machine.inner draw points,
      Nonempty (ProgramFirstStreamRead.First outer world (fieldPhase draw.request).pending.input) ∧
        (NativeParentLedger.direct native.parent.input).Sublist (NativeParentLedger.direct (fieldPhase draw.request).pending.input) ∧
        ∀ admitted source received
          (count : received.length = (shape native).width.val)
          (widths : ∀ point ∈ received, point.length = (shape native).numVariables.val-1),
          work.machine.inner.state.equalities = [received] →
          NativeGoldSingleZeroRecovery.EqualityMiss (shape native) admitted received count widths source →
          ∃ budget, (NativeGoldEqualityVectorLaw.values (shape native).width.val ((shape native).numVariables.val-1) budget
            (fieldPhase draw.request) world).elim False
              (NativeGoldEqualityVectorLaw.Miss (NativeGoldSingleEqualityValues.slices (shape native) admitted source)) := by
  classical
  let native := nativeContext ctx prior reached
  have origin := NativeGoldKeySwitchExtraction.program_origin native ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) (initialized_native ctx memory world prior reached work progress computed)
  have finished : (execute (shape native) native.input.proof.extraction.zero native.zeroFuel
      (initial native.parent (shape native) native.input.proof.extraction.zero) world).1.inner.control = .finished [work.claim] := by
    rw [←origin.machine]
    exact origin.finished
  obtain ⟨draw,points,facts,source,budget,sampled⟩ := NativeGoldSingleEqualityValues.initialized native.parent (shape native)
    native.input.proof.extraction.zero native.zeroFuel world [work.claim] finished
  rw [←origin.machine] at facts
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have width : (shape native).width.val = 4 := geometry.2.1
  have arity : (shape native).numVariables.val = 9 := geometry.1
  have count : draw.request.count.val = 32 := facts.header.2.2.2.trans (by rw [width,arity])
  have inside := NativeFieldCollectorLogs.mono source
    ((ConstructedGoldClassicalExtractionEqualityExposure.zero_observed ctx memory world prior reached work progress computed).trans observed)
  have first := NativeFieldCollectorLogs.first outer inside facts.completed.2.1 (by omega) (by decide +kernel)
  have framed : NativeTranscriptFraming.Framed native.parent :=
    ConstructedGoldClassicalKeySwitchFrames.initialized_lookup ctx memory world prior reached work progress computed bits
  have kept := NativeGoldSingleEqualitySources.parent_sources native.parent (shape native) draw.request facts.header
    (NativeGoldSingleEqualitySources.product_shape_fits _) framed
  refine ⟨draw,points,facts,first,kept,?_⟩
  intro admitted candidate received count widths stored miss
  have samePoints : received = points := (List.cons.inj (stored.symm.trans facts.stored)).1
  subst received
  refine ⟨budget,?_⟩
  rw [sampled]
  exact NativeGoldSingleEqualityValues.miss_event (shape native) admitted points facts.count facts.widths candidate miss

/-- Equality-point disjunct of `AlgebraicResidual`: a nonzero slice of the
candidate relation vanishes at every stored equality point. -/
def EqualityResidual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) : Prop :=
  let native := nativeContext (original ctx) prior reached
  ∃ (admitted : Admitted (shape native)) (points : List (List NativeFieldRepresentation.GoldWord))
    (count : points.length = (shape native).width.val)
    (widths : ∀ point ∈ points, point.length = (shape native).numVariables.val-1),
    work.machine.inner.state.equalities = [points] ∧
      NativeGoldSingleZeroRecovery.EqualityMiss (shape native) admitted points count widths
        (NativeGoldExtractionRecovery.original native work
          (candidate dummy (original ctx) memory world prior reached work progress computed view radius))

/-- First-round disjunct of `AlgebraicResidual`: every mixing row and point
challenge hides the difference between the sent and honest first polynomials. -/
def HidingResidual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) : Prop :=
  let native := nativeContext (original ctx) prior reached
  ∃ info, ∃ admitted : Admitted (shape native), ∃ draw first claim points,
    ∃ facts : NativeGoldSingleFirstData.Facts world (shape native) native.input.proof.extraction.zero work.machine.inner draw first claim points,
      ∃ (count : native.input.proof.extraction.zero.first.val.length = (shape native).width.val)
        (widths : ∀ message ∈ native.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
        NativeGoldSingleZeroRecovery.FirstHiding world (shape native) native.input.proof.extraction.zero work.machine.inner info admitted
          draw first claim points facts count widths
          (NativeGoldExtractionRecovery.original native work
            (candidate dummy (original ctx) memory world prior reached work progress computed view radius))

/-- Tail-round disjunct of `AlgebraicResidual`: at some tail round every lane
challenge is a root of the nonzero difference between the sent and honest
round polynomials of the folded candidate. -/
def TailResidual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) : Prop :=
  let native := nativeContext (original ctx) prior reached
  ∃ info, ∃ admitted : Admitted (shape native), ∃ draw first claim points,
    ∃ facts : NativeGoldSingleFirstData.Facts world (shape native) native.input.proof.extraction.zero work.machine.inner draw first claim points,
      NativeGoldSingleTailRecovery.RootEvent world (shape native) native.input.proof.extraction.zero work.machine.inner info admitted
        (NativeGoldSingleFirstTailSource.reduced world (shape native) native.input.proof.extraction.zero work.machine.inner
          draw first claim points facts
          (NativeGoldExtractionRecovery.original native work
            (candidate dummy (original ctx) memory world prior reached work progress computed view radius)))

/-- `AlgebraicResidual` is one of its three named events. -/
theorem algebraic_cases {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history)
    (failed : AlgebraicResidual dummy ctx memory world prior reached work progress computed view) :
    EqualityResidual dummy ctx memory world prior reached work progress computed view ∨
      HidingResidual dummy ctx memory world prior reached work progress computed view ∨
      TailResidual dummy ctx memory world prior reached work progress computed view := by
  obtain ⟨info,admitted,draw,first,claim,points,facts,count,widths,equality | hidden | tail⟩ := failed
  · exact Or.inl ⟨admitted,points,facts.equalityCount,facts.equalityWidths,facts.equalities,equality⟩
  · exact Or.inr (Or.inl ⟨info,admitted,draw,first,claim,points,facts,count,widths,hidden⟩)
  · exact Or.inr (Or.inr ⟨info,admitted,draw,first,claim,points,facts,tail⟩)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicExposure
