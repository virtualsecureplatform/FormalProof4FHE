module
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchInputProbability
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchNTTProbability
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchProductProbability
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchReconstructionProbability
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchExtraction
public import FormalProof4FHE.HasteBoots.RetainedExtractionHistory
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchExtractionHistory
public import FormalProof4FHE.HasteBoots.PackedPBSReachedKeySwitch
public import FormalProof4FHE.HasteBoots.CheckpointHistoryChain
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionFrame
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchComparisonsHistory
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionNTT
public import FormalProof4FHE.HasteBoots.ExecutedExtractionNTTLink
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionSemantics
public import FormalProof4FHE.HasteBoots.PackedPBSHonestIncrementEvents
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupIncrement
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction
public import FormalProof4FHE.HasteBoots.RetainedExtractionAssembly
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssembly
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindPrefix
public import FormalProof4FHE.HasteBoots.RetainedContinuationBad
@[expose] public section

/-! Earlier blind-rotation events in the actual joint setup and complete PBS
verifier have no more safe probability than in its retained monomial prefix.
The full setup return and one final authentication exclusion are preserved. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability
open OracleSpec OracleComp
open PackedPBSKeySwitchExtraction
open NativeRootMessage (Digest)
open PackedPBSSecondComparisons (sharedScheme)
noncomputable section
variable {q finalC bits d b c r k n front suffix m queries height : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message : Type}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin b → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^front) b)]
  [SampleableType (Fin queries → Fin (2^height))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n b)] [SampleableType (Fin b → Fin b → ZMod q)]

variable (length : 2^c*b = 2^(finalC+2)) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^((finalC+2)+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (base : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    b c r k front suffix m queries height)
  (hs : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory b n front suffix m queries height)
  (nodesEnough : 2*b ≤ q) (radix : ZMod q)
  (linearBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) b front suffix m queries height)

variable {Helper Selection Root Data : Type}

variable {SecondHelper SecondSelection SecondRoot SecondData : Type}


variable {AccResponse : Type} {accB accC accR accFront accSuffix accM accQueries accHeight : ℕ}
  [SampleableType (Fin accB → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^accFront) accB)]
  [SampleableType (Fin accQueries → Fin (2^accHeight))]

variable {lanes cells rows rounds : ℕ}

variable {MonoResponse MonoCommitMemory : Type} {monoK monoFront monoSuffix monoM monoQueries monoHeight : ℕ}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)] [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^monoFront) (2^lanes))]
  [SampleableType (Fin monoQueries → Fin (2^monoHeight))]

variable {ZeroResponse ZeroCommitMemory : Type} {zeroFront zeroSuffix zeroM zeroQueries zeroHeight : ℕ}

  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]
  [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^zeroFront) (2^lanes))]
  [SampleableType (Fin zeroQueries → Fin (2^zeroHeight))]

variable {InputResponse InputCommitMemory : Type} {inputFront inputSuffix inputM inputQueries inputHeight : ℕ}

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^inputFront) 4)]
  [SampleableType (Fin inputQueries → Fin (2^inputHeight))]

variable {FinalResponse FinalCommitMemory : Type} {finalD : ℕ}
  [SampleableType (Fin 4 → Fin 1 → ZMod q)] [SampleableType (Fin 4 → ZMod q)]

variable {ProductResponse ProductCommitMemory : Type}
  [SampleableType (PackedZeroReduction.Points (ZMod q) finalC 4)]
  [SampleableType (Fin 4 → Fin 4 → ZMod q)]

variable {ReconstructionResponse ReconstructionCommitMemory : Type}

variable {RetainedMemory FinalSelectionValue FinalRootValue FinalDataValue : Type}
  {repetitions : Fin finalD → ℕ}

variable {dimension : ℕ} {ExtractionResponse ExtractionCommitMemory : Type}

variable (dummy : Digest) (first : PackedPBSComparisonStage.Scheme Cfg Input Memory Helper (PackedPBSKeySwitchReconstruction.ComparisonReturn (Selection := Selection) (Root := Root) (Data := Data) (Memory := Memory)) d)
    (second : PackedPBSComparisonStage.Scheme Cfg Input Memory SecondHelper (SecondSelection × ShortCircuitSequence.Outcome SecondRoot SecondData Memory) d)
    (secondBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
      (2*d+2) b front suffix m queries height)
    (accumulators : Fin 4 → NativeGoldParameterStore.Reference) (factory : Memory → (AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
  accB accC accR accFront accSuffix accM accQueries accHeight))
    (monoLength : 2^cells*(2^lanes) = 2^(finalC+2)) (evaluations : PackedPBSMonomialReferences.Evaluations)
    (monoBase : Bool → Memory → (AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
  (2^lanes) cells (rows+1) monoK monoFront monoSuffix monoM monoQueries monoHeight))
    (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
    (zeroNodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
    (rotations : Fin rounds → Fin (2*(2^(cells+lanes)))) (zeroBase : Memory → (AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
  (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
  Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows) zeroFront zeroSuffix zeroM zeroQueries zeroHeight))
    (accLength : 2^accC*accB = 2^(finalC+2)) (inputReference : NativeGoldParameterStore.Reference)
    (inputLength : 2^finalC*4 = 2^(finalC+2)) (inputSmall : 2*4 ≤ q) (inputBase : Memory → (AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
  4 (1+finalC) inputFront inputSuffix inputM inputQueries inputHeight))
    (finalFamily : PackedPBSOriginalReferences.Family finalD) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^finalC*4 = 2^(finalC+2))
    (finalBase : Fin (finalD+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory first.heights 4 finalC 1 4)
    [∀ index memory side, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((finalBase index memory).code side).front) 4)]
    [∀ index memory side, SampleableType (Fin ((finalBase index memory).code side).queries → Fin (2^first.heights ((finalBase index memory).tag side)))]
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (productBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := finalD) (b := 4) (n := finalC)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := first.heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((productBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((productBase memory).code factor).queries → Fin (2^first.heights ((productBase memory).tag factor)))]
    (reconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory first.heights (2*finalD+2) 4 (1+finalC))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((reconstructionBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((reconstructionBase memory).code factor).queries → Fin (2^first.heights ((reconstructionBase memory).tag factor)))]
    (comparisonBase : (memory : Memory) → PackedPBSComparisonStage.Scheme Cfg Input Memory ((fun (_ : Memory) => (Fin (∑ i, repetitions i) → Digest) × RetainedMemory) memory) ((fun memory => (fun (_ : Memory) => FinalSelectionValue) memory × ShortCircuitSequence.Outcome ((fun (_ : Memory) => FinalRootValue) memory) ((fun (_ : Memory) => FinalDataValue) memory) Memory) memory) finalD)
    (extractionLog : finalC+2 = (finalC+2)) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (extractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := finalC) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory)
      (CommitMemory := ExtractionCommitMemory) (heights := first.heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((extractionBase memory).code factor).front) (2^2))]
    [∀ memory factor, SampleableType (Fin ((extractionBase memory).code factor).queries → Fin (2^first.heights ((extractionBase memory).tag factor)))]





variable (original : NativeKeySwitch.Key q (2^(finalC+2)) finalD)
    (setupParameters : Fin finalD → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights 4)
    (controlParameters : Fin (2*d) → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights (2^lanes))
    (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))



/-- The literal complete monomial return before known-input verification. -/
abbrev MonomialReturn := PackedPBSKeySwitchInput.BeforeInput (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := b) (c := c) (r := r) (k := k) (n := n)
    (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse)
    (accB := accB) (accC := accC) (accR := accR) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight)
    (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows)
    (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight)
    (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second

omit [SampleableType (PackedZeroReduction.Points (ZMod q) finalC 4)]
  [SampleableType (Fin 4 → Fin 4 → ZMod q)] in
private theorem ntt_earlier_safe_event_le
    (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
    (event : MonomialReturn (q := q) (Response := Response) (CommitMemory := CommitMemory) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse) (accB := accB) (accC := accC) (accR := accR) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows) (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second → Prop) :
    Pr{let outcome ← PackedPBSKeySwitchNTT.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase initial}[
      event outcome.1.1 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSKeySwitchNTT.finalState psi primitive hs first second finalFamily finalNodes finalLength finalBase outcome)] ≤
    Pr{let before ← PackedPBSMonomialProduct.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase initial}[
      event before ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSMonomialProduct.finalState first second before)] := by
  exact (PackedPBSKeySwitchNTTProbability.earlier_safe_event_le length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase initial (fun before => event before.1)).trans
    (PackedPBSKeySwitchInputProbability.earlier_safe_event_le length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase initial event)

private theorem reconstruction_earlier_safe_event_le
    (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
    (event : MonomialReturn (q := q) (Response := Response) (CommitMemory := CommitMemory) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse) (accB := accB) (accC := accC) (accR := accR) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows) (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second → Prop) :
    Pr{let outcome ← PackedPBSKeySwitchReconstruction.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase (2^bits : ZMod q) reconstructionBase initial}[
      event outcome.1.1.1.1 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSKeySwitchReconstruction.finalState first second finalBase productBase reconstructionBase outcome)] ≤
    Pr{let before ← PackedPBSMonomialProduct.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase initial}[
      event before ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSMonomialProduct.finalState first second before)] := by
  have throughReconstruction := PackedPBSKeySwitchReconstructionProbability.earlier_safe_event_le length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase (2^bits : ZMod q) reconstructionBase initial (fun previous => event previous.1.1.1)
  have throughProduct := PackedPBSKeySwitchProductProbability.earlier_safe_event_le length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase initial (fun previous => event previous.1.1)
  refine throughReconstruction.trans (throughProduct.trans ?_)
  refine le_trans (le_of_eq ?_) (ntt_earlier_safe_event_le length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase initial event)
  apply prEvent_congr
  intro outcome
  cases selected : outcome.2 <;>
    simp only [PackedPBSKeySwitchProduct.beforeState,PackedPBSKeySwitchNTT.finalState,selected]

/-- All later key-switch stages can only reduce a fixed earlier safe event.
The final history exclusion is propagated without a new collision charge. -/
theorem comparison_earlier_safe_event_le
    (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
    (event : MonomialReturn (q := q) (Response := Response) (CommitMemory := CommitMemory) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse) (accB := accB) (accC := accC) (accR := accR) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows) (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second → Prop) :
    Pr{let outcome ← PackedPBSKeySwitchComparisons.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase (2^bits : ZMod q) reconstructionBase comparisonBase initial}[
      event outcome.1.1.1.1.1 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSKeySwitchComparisons.finalState first second finalBase productBase reconstructionBase comparisonBase outcome)] ≤
    Pr{let before ← PackedPBSMonomialProduct.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase initial}[
      event before ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSMonomialProduct.finalState first second before)] := by
  have throughComparison := RetainedPaddedComparison.earlier_safe_event_le
    (fun memory => KeySwitchPaddedReconstruction.stage (reconstructionBase memory) hs.encoding inputReference
      finalFamily finalNodes (2^bits : ZMod q)) comparisonBase (fun previous => previous.2)
    (PackedPBSKeySwitchReconstruction.finalState first second finalBase productBase reconstructionBase) dummy
    (PackedPBSKeySwitchReconstruction.witness length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase (2^bits : ZMod q) reconstructionBase initial)
    (fun previous => event previous.1.1.1.1)
  exact throughComparison.trans (reconstruction_earlier_safe_event_le (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase initial event)

/-- Average the contraction over both actual honest key setups, retaining the
generated control roots and the populated state in the earlier event. -/
theorem increment_earlier_safe_event_le
    (event : (HonestJointKeySetup.Result (levels := d) (keyLevels := finalD) (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height)) → MonomialReturn (q := q) (Response := Response) (CommitMemory := CommitMemory) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse) (accB := accB) (accC := accC) (accR := accR) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows) (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second → Prop) :
    Pr{let outcome ← PackedPBSJointSetupIncrement.witness (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase original setupParameters controlParameters controls}[
      event outcome.1 outcome.2.1.1.1.1.1 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSKeySwitchComparisons.finalState first second finalBase productBase reconstructionBase comparisonBase outcome.2)] ≤
    Pr{let outcome ← (do
      let built ← HonestJointKeySetup.witness controlParameters setupParameters hs.encoding psi controls original
        (QueryImpl.ofLift unifSpec ProbComp) dummy (RecordedSourceCoherence.Shape Cfg height)
      let before ← PackedPBSMonomialProduct.witness length psi primitive (HonestControlKeySetup.withKeys family built.1.1)
        inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength
        evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase built.2.2
      pure (built,before))}[
      event outcome.1 outcome.2 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSMonomialProduct.finalState first second outcome.2)] := by
  unfold PackedPBSJointSetupIncrement.witness
  -- Expose the returned pair before applying the functor laws.
  dsimp only [PackedPBSJointSetupIncrement.JointResult,PackedPBSJointSetupIncrement.ExecutionResult]
  apply prEvent_bind_mono_of_forall_le
  intro built
  rw [bind_pure_comp (m := ProbComp),prEvent_map]
  rw [bind_pure_comp (m := ProbComp),prEvent_map]
  exact comparison_earlier_safe_event_le (bits := bits)
      (length := length)
      (psi := psi)
      (primitive := primitive)
      (family := (HonestControlKeySetup.withKeys family built.1.1))
      (inputs := inputs)
      (base := base)
      (hs := hs)
      (nodesEnough := nodesEnough)
      (radix := radix)
      (linearBase := linearBase)
      (dummy := dummy)
      (first := first)
      (second := second)
      (secondBase := secondBase)
      (accumulators := accumulators)
      (factory := factory)
      (monoLength := monoLength)
      (evaluations := evaluations)
      (monoBase := monoBase)
      (firstSmall := firstSmall)
      (roundSmall := roundSmall)
      (zeroNodesEnough := zeroNodesEnough)
      (rotations := rotations)
      (zeroBase := zeroBase)
      (accLength := accLength)
      (inputReference := inputReference)
      (inputLength := inputLength)
      (inputSmall := inputSmall)
      (inputBase := inputBase)
      (finalFamily := (ExecutedHonestProductKey.withKeys finalFamily built.2.1))
      (finalNodes := finalNodes)
      (finalLength := finalLength)
      (finalBase := finalBase)
      (productFirstSmall := productFirstSmall)
      (productRoundSmall := productRoundSmall)
      (productNodes := productNodes)
      (productBase := productBase)
      (reconstructionBase := reconstructionBase)
      (comparisonBase := comparisonBase)
      (initial := built.2.2) (event := event built)

/-- A fixed earlier blind event, with its actual setup result, has at most the
same safe probability after every key-switch stage and optional extraction.
No later continuation is required to be lossless. -/
theorem earlier_safe_event_le
    (event : (HonestJointKeySetup.Result (levels := d) (keyLevels := finalD) (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height)) → MonomialReturn (q := q) (Response := Response) (CommitMemory := CommitMemory) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse) (accB := accB) (accC := accC) (accR := accR) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows) (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second → Prop) :
    Pr{let outcome ← PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase original setupParameters controlParameters controls}[
      event outcome.1.1 outcome.1.2.1.1.1.1.1 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase outcome)] ≤
    Pr{let outcome ← (do
      let built ← HonestJointKeySetup.witness controlParameters setupParameters hs.encoding psi controls original
        (QueryImpl.ofLift unifSpec ProbComp) dummy (RecordedSourceCoherence.Shape Cfg height)
      let before ← PackedPBSMonomialProduct.witness length psi primitive (HonestControlKeySetup.withKeys family built.1.1)
        inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength
        evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase built.2.2
      pure (built,before))}[
      event outcome.1 outcome.2 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
        (PackedPBSMonomialProduct.finalState first second outcome.2)] := by
  have extraction := PackedPBSJointSetupExtraction.earlier_safe_event_le (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase original setupParameters controlParameters controls
    (fun previous => event previous.1 previous.2.1.1.1.1.1)
  exact extraction.trans (increment_earlier_safe_event_le (bits := bits)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (hs := hs)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := linearBase)
    (dummy := dummy)
    (first := first)
    (second := second)
    (secondBase := secondBase)
    (accumulators := accumulators)
    (factory := factory)
    (monoLength := monoLength)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (accLength := accLength)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := inputBase)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (reconstructionBase := reconstructionBase)
    (comparisonBase := comparisonBase)
    (original := original)
    (setupParameters := setupParameters)
    (controlParameters := controlParameters)
    (controls := controls)
    (event := event))

end
end FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability
