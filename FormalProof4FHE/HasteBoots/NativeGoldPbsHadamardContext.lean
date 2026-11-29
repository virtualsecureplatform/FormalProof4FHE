module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
public import FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape
public import FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
@[expose] public section

/-! Assemble the arithmetic gate called by canonical PBS from its original
parameter objects and root arrays. The enclosing PBS binding/dispatcher is
not modeled here: its parent, proof and execution budgets are explicit.
Digit counts, shape and factor array are computed, never certificates. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeGoldRelationVerification (Context)
open NativeSharedLookupParent (Oracle)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)

structure Input where
  bits : NativeGoldPbsDigits.Bits
  logicalLength : Usize
  repetitions : Usize
  coefficients : Parameters Stored
  evaluations : Parameters Stored
  key : Parameters Stored
  evaluationRoots : Vector Digest
  keyRoots : Vector Digest

structure Runtime where
  tables : NativeGoldBlockCode.Tables
  parent : Transcript
  proof : NativeGoldRelationVerification.Proof
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ

structure Built where
  digits : Usize
  pairs : Usize
  context : Context

def double (digits : Usize) : Option Usize :=
  if fits : 2*digits.val < 2^64 then some ⟨2*digits.val,fits⟩ else none

theorem double_spec (digits pairs : Usize) (computed : double digits = some pairs) :
    pairs.val = 2*digits.val := by
  unfold double at computed
  split at computed
  · cases Option.some.inj computed
    rfl
  · contradiction

def construct (input : Input) (runtime : Runtime) : Option Built := do
  let digits ← NativeGoldPbsDigits.count input.bits input.logicalLength input.repetitions
  let pairs ← double digits
  let shape ← NativeGoldPbsHadamardShape.build input.evaluations.numVariables input.coefficients.width pairs
  let sources ← NativeGoldPbsHadamardSources.build pairs input.evaluations input.key input.evaluationRoots input.keyRoots
  pure ⟨digits,pairs,⟨runtime.tables,runtime.parent,shape,sources,runtime.proof,runtime.zeroFuel,runtime.fieldFuel,runtime.workerFuel⟩⟩

theorem construct_spec (input : Input) (runtime : Runtime) (built : Built)
    (computed : construct input runtime = some built) :
    NativeGoldPbsDigits.count input.bits input.logicalLength input.repetitions = some built.digits ∧
      built.pairs.val = 2*built.digits.val ∧
      NativeGoldPbsHadamardShape.build input.evaluations.numVariables input.coefficients.width built.pairs = some built.context.shape ∧
      NativeGoldPbsHadamardSources.build built.pairs input.evaluations input.key input.evaluationRoots input.keyRoots = some built.context.sources ∧
      built.context.tables = runtime.tables ∧ built.context.parent = runtime.parent ∧ built.context.proof = runtime.proof ∧
      built.context.zeroFuel = runtime.zeroFuel ∧ built.context.fieldFuel = runtime.fieldFuel ∧ built.context.workerFuel = runtime.workerFuel := by
  obtain ⟨digits,digitAt,next⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨pairs,pairAt,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨shape,shapeAt,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨sources,sourceAt,same⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj same
  exact ⟨digitAt,double_spec digits pairs pairAt,shapeAt,sourceAt,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem counts (input : Input) (runtime : Runtime) (built : Built)
    (computed : construct input runtime = some built) :
    0 < built.digits.val ∧ built.digits.val ≤ 64 ∧ built.pairs.val = 2*built.digits.val ∧
      input.evaluationRoots.val.length = 2*built.digits.val+1 ∧ input.keyRoots.val.length = 2*built.digits.val ∧
      built.context.shape.numFactors.val = 4*built.digits.val+1 ∧
      built.context.sources.val.length = built.context.shape.numFactors.val ∧
      built.context.shape.terms.val.length = 2*built.digits.val+1 := by
  obtain ⟨digitAt,pairAt,shapeAt,sourceAt,_⟩ := construct_spec input runtime built computed
  obtain ⟨_,_,positive,bound⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ digitAt
  obtain ⟨_,_,_,factorAt,_⟩ := NativeGoldPbsHadamardShape.build_spec _ _ _ _ shapeAt
  obtain ⟨checked,_⟩ := NativeGoldPbsHadamardSources.build_spec _ _ _ _ _ _ sourceAt
  have sourceSize := NativeGoldPbsHadamardSources.source_count _ _ _ _ _ _ sourceAt
  have termSize := NativeGoldPbsHadamardShape.term_count _ _ _ _ shapeAt
  refine ⟨positive,bound,pairAt,?_,?_,?_,?_,?_⟩ <;> omega

theorem original_evaluation (input : Input) (runtime : Runtime) (built : Built)
    (computed : construct input runtime = some built) (index : Fin (built.pairs.val+1)) :
    ∃ source, built.context.sources.val[2*index.val]? = some source ∧ source.parameters = input.evaluations ∧
      input.evaluationRoots.val[index.val]? = some source.root :=
  NativeGoldPbsHadamardSources.evaluation_getter _ _ _ _ _ _ (construct_spec input runtime built computed).2.2.2.1 index

theorem original_key (input : Input) (runtime : Runtime) (built : Built)
    (computed : construct input runtime = some built) (index : Fin built.pairs.val) :
    ∃ source, built.context.sources.val[2*index.val+1]? = some source ∧ source.parameters = input.key ∧
      input.keyRoots.val[index.val]? = some source.root :=
  NativeGoldPbsHadamardSources.key_getter _ _ _ _ _ _ (construct_spec input runtime built computed).2.2.2.1 index

theorem initialized {Memory : Type} (input : Input) (runtime : Runtime) (built : Built)
    (computed : construct input runtime = some built) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (query : NativeGoldPcsWire.Query) (parent : Transcript) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program built.context choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done progress)) :
    progress.receipts.length = 4*built.digits.val+1 ∧
      NativeGoldPackedTerminal.check built.context.shape claim built.context.proof.values.val = true ∧
      prepared.parent = NativeGoldRelationPreflight.bindSources runtime.parent built.context.shape prepared.keys ∧
      List.Forall₂ (fun source key =>
        (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row source.parameters) world).run.1 = some key.1 ∧
          key.2 = source.root) built.context.sources.val prepared.keys.val := by
  have size := counts input runtime built computed
  have openings := NativeGoldRelationAccepted.opening_count built.context choose memory world prepared machine claim query parent progress executed
  have bound := NativeGoldRelationAccepted.source_origin built.context choose memory world prepared machine claim query parent progress executed
  have terminal := (NativeGoldRelationAccepted.algebra_contract built.context choose memory world prepared machine claim query parent progress executed).2.1
  have parentAt := (construct_spec input runtime built computed).2.2.2.2.2.1
  rw [parentAt] at bound
  exact ⟨by omega,terminal,bound.2.2.1,bound.2.2.2⟩

end FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext
