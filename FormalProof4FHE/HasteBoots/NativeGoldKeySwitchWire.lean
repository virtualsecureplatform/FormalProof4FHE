module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
public import FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop
public import FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
@[expose] public section

/-! Original shared final key-switch proof and trusted parameter borrows.
The key, accumulator endpoint and requested output remain caller objects.
Brakedown normalization/validation of received values is the native identity. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire
open NativeGoldBlockCode (Stored Tables)
open NativeBrakedownContext (Parameters)
open NativeGoldPbsSetupWire (SwitchingKey SwitchingConfig)
open NativeLookupRequestWire (Row)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open NativeUsizeMessage (Usize)

abbrev Parameters := Fin 6 → NativeBrakedownContext.Parameters Stored
structure Extraction where
  zero : NativeGoldPackedZeroWire.Instance
  value : Row
  opening : NativeGoldPcsOpening.Opening
structure Proof where
  coefficients : Vector Digest
  evaluations : Vector Digest
  input : Digest
  inputOpening : NativeGoldPcsOpening.Opening
  ntt : Vector NativeGoldNttRelationWire.Proof
  product : NativeGoldRelationVerification.Proof
  decomposition : NativeGoldRadixProgram.Proof
  extraction : Extraction
structure Input where
  parameters : Parameters
  key : SwitchingKey
  accumulator : Row
  outputA : Row
  outputB : GoldWord
  proof : Proof
def decomposition (config : SwitchingConfig) : Option NativeGoldRadixBinding.Config :=
  (NativeGoldPbsValidation.checked (2*config.n.val)).map (fun length => ⟨config.bits,length,config.repetitions⟩)
def digits (config : SwitchingConfig) : Option Usize :=
  (decomposition config).bind NativeGoldRadixBinding.count
def geometry (config : SwitchingConfig) (pp : NativeBrakedownContext.Parameters Stored) : Bool :=
  NativeGoldPbsValidation.power pp.width.val && decide (pp.width.val ≤ config.n.val ∧
    pp.numVariables.val = (2*config.n.val/pp.width.val).log2)
def tasks (input : Input) : List (NativeBrakedownContext.Parameters Stored × (Unit → Bool)) :=
  ([0,1,2,3,4] : List (Fin 6)).map (fun i => (input.parameters i,fun _ =>
    geometry input.key.config (input.parameters i) && decide ((input.parameters i).width = (input.parameters 0).width)))
def dimensions (input : Input) (count : Usize) : Bool :=
  let width := (input.parameters 0).width.val
  decide (3 ≤ width ∧ ((input.parameters 5).width.val = width ∨ (input.parameters 5).width.val = 3) ∧
    (input.parameters 5).numVariables.val = (input.parameters 0).numVariables.val+width.log2 ∧
    input.key.roots.val.length = count.val ∧ input.accumulator.val.length = 2*input.key.config.n.val ∧
    input.outputA.val.length = input.key.config.lwe.val)
def privateCounts (input : Input) (count : Usize) : Bool :=
  decide (input.proof.coefficients.val.length = count.val+1 ∧ input.proof.evaluations.val.length = count.val+1)
def nttCounts (input : Input) (count : Usize) : Bool := decide (input.proof.ntt.val.length = count.val+1)
def sources (input : Input) := NativeGoldPbsParameters.publicSources (input.parameters 0) input.proof.coefficients
def evaluations (input : Input) := NativeGoldPbsParameters.publicSources (input.parameters 1) input.proof.evaluations
def nttItems (input : Input) : List NativeGoldPbsNttLoop.Item :=
  ((sources input).val.zip (evaluations input).val).zip input.proof.ntt.val
def productShape (input : Input) (count : Usize) : Option NativeGoldPackedShape.Shape :=
  (NativeGoldPbsValidation.checked (2*count.val+1)).bind (fun factors =>
    ((List.range count.val).mapM (fun i =>
      (NativeGoldPbsValidation.checked (2*i)).bind (fun first =>
        (NativeGoldPbsValidation.checked (2*i+1)).map (fun last =>
          ((1,⟨[first,last],by change 2 < 2^64; decide⟩) : NativeGoldPackedShape.Term))))).bind (fun terms =>
      (NativeGoldPbsValidation.checked (2*count.val)).bind (fun last =>
        let term : NativeGoldPackedShape.Term := (NativeGoldArithmetic.neg 1,⟨[last],by change 1 < 2^64; decide⟩)
        if fits : (terms++[term]).length < 2^64 then
          some ⟨(input.parameters 1).numVariables,(input.parameters 1).width,factors,
            ⟨terms++[term],fits⟩⟩ else none)))
def productSources (input : Input) (count : Usize) (keys : Vector (NativeSharedLookupParent.Oracle Stored)) :=
  NativeGoldNttRelationData.vector
    (((((evaluations input).val.take count.val).zip keys.val).flatMap (fun pair => [pair.1,pair.2])) ++
      ((evaluations input).val.drop count.val).take 1)

theorem digits_spec (config : SwitchingConfig) (count : Usize) (computed : digits config = some count) :
    ∃ cfg, decomposition config = some cfg ∧ NativeGoldRadixBinding.count cfg = some count ∧
      cfg.bits = config.bits ∧ cfg.logicalLength.val = 2*config.n.val ∧ cfg.repetitions = config.repetitions := by
  obtain ⟨cfg,cfgAt,countAt⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨length,lengthAt,same⟩ := Option.map_eq_some_iff.mp cfgAt
  cases same
  exact ⟨_,cfgAt,countAt,rfl,NativeGoldPbsValidation.checked_spec _ _ lengthAt,rfl⟩
theorem privateCounts_spec (input : Input) (count : Usize) (computed : privateCounts input count = true) :
    input.proof.coefficients.val.length = count.val+1 ∧ input.proof.evaluations.val.length = count.val+1 := of_decide_eq_true computed
theorem nttCounts_spec (input : Input) (count : Usize) (computed : nttCounts input count = true) :
    input.proof.ntt.val.length = count.val+1 := of_decide_eq_true computed
theorem productShape_count (input : Input) (count : Usize) (shape : NativeGoldPackedShape.Shape)
    (computed : productShape input count = some shape) : shape.numFactors.val = 2*count.val+1 := by
  obtain ⟨factors,factorsAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨terms,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · cases Option.some.inj rest
    exact NativeGoldPbsValidation.checked_spec _ _ factorsAt
  · cases rest

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire
