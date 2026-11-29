module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearSampling
public import FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
@[expose] public section

/-! Native canonical accumulator shape, raw public endpoints and proof fields.
All seven original source contexts are bound before independent lane draws.
Brakedown endpoint normalization and proof-value validation retain raw words. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Codec Vector product transport vector usize)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Row Table)
open NativeGoldBatchOpening (Opening)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

structure Shape where
  polynomialSize : Usize
  rounds : Usize
  paddedRounds : Usize
  deriving DecidableEq
def shapeEquiv : (Usize × Usize × Usize) ≃ Shape where
  toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
  invFun := fun x => (x.polynomialSize,x.rounds,x.paddedRounds)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
def shapeCodec : Codec Shape := transport (product usize (product usize usize)) shapeEquiv
def construct (n rounds : Usize) : Option Shape :=
  if NativeGoldPbsValidation.power n.val && decide (rounds.val ≠ 0) then
    (NativeGoldPbsValidation.checked (2^(NativeGoldBlockCode.nextLog rounds.val))).bind (fun padded =>
      (NativeGoldPbsValidation.checked (n.val*padded.val*2)).map (fun _ => ⟨n,rounds,padded⟩))
  else none
def coefficientVariables (shape : Shape) (width : Usize) : Option ℕ :=
  if NativeGoldPbsValidation.power width.val && decide (width.val ≤ shape.polynomialSize.val) then
    some (shape.polynomialSize.val/width.val).log2 else none
def rowVariables (shape : Shape) : ℕ := shape.paddedRounds.val.log2
def dimensions (shape : Shape) (first : Oracle Stored) : Bool :=
  match coefficientVariables shape first.parameters.width with
  | none => false
  | some c => decide (first.parameters.numVariables.val = c+rowVariables shape+1)
structure Proof where
  values : Vector Table
  openings : Vector Opening
def proofEquiv : (Vector Table × Vector Opening) ≃ Proof where
  toFun := fun x => ⟨x.1,x.2⟩
  invFun := fun x => (x.values,x.openings)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
def proofCodec : Codec Proof := transport (product (vector NativeLookupRequestWire.tableCodec) (vector NativeGoldBatchOpening.codec)) proofEquiv
def valid (shape : Shape) (initial final : Row) (sources : Vector (Oracle Stored)) (first : Oracle Stored) : Bool :=
  decide (sources.val.length = 7 ∧ initial.val.length = 2*shape.polynomialSize.val ∧ final.val.length = initial.val.length) &&
    dimensions shape first && sources.val.all (fun source => decide (source.parameters.width = first.parameters.width ∧
      source.parameters.numVariables = first.parameters.numVariables)) && decide (2*first.parameters.width.val < NativeFields.goldilocksModulus)
def payload (shape : Shape) (initial final : Row) (keys : Vector NativeCanonicalLookupWire.Source) : Input :=
  shapeCodec.encode shape ++ (NativeLookupRequestWire.rowCodec.encode initial ++ (NativeLookupRequestWire.rowCodec.encode final ++
    (vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys))
def append (parent : Transcript) (shape : Shape) (initial final : Row) (keys : Vector NativeCanonicalLookupWire.Source) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed accumulator canonical linkage v1") (payload shape initial final keys)
structure Bound where
  first : Oracle Stored
  keys : Vector NativeCanonicalLookupWire.Source
  parent : Transcript
def binding (parent : Transcript) (shape : Shape) (initial final : Row) (sources : Vector (Oracle Stored)) : Program (Option Bound) :=
  match sources.val.head? with
  | none => .pure none
  | some first => if valid shape initial final sources first then
      bind (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources.val) (fun keys => match keys with
        | none => .pure none
        | some keys => if fits : keys.length < 2^64 then
            .pure (some ⟨first,⟨keys,fits⟩,append parent shape initial final ⟨keys,fits⟩⟩)
          else .pure none)
    else .pure none

theorem shape_prefix (shape : Shape) (suffix : Input) :
    shapeCodec.read (shapeCodec.encode shape ++ suffix) = some (shape,suffix) := shapeCodec.read_encode _ _
theorem proof_prefix (proof : Proof) (suffix : Input) :
    proofCodec.read (proofCodec.encode proof ++ suffix) = some (proof,suffix) := proofCodec.read_encode _ _
theorem construct_spec (n rounds : Usize) (shape : Shape) (computed : construct n rounds = some shape) :
    shape.polynomialSize = n ∧ shape.rounds = rounds ∧ shape.paddedRounds.val = 2^(NativeGoldBlockCode.nextLog rounds.val) ∧
      n.val*shape.paddedRounds.val*2 < 2^64 := by
  unfold construct at computed
  split at computed
  · obtain ⟨padded,paddedAt,rest⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨size,sizeAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨rfl,rfl,NativeGoldPbsValidation.checked_spec _ _ paddedAt,
      (NativeGoldPbsValidation.checked_spec _ _ sizeAt) ▸ size.isLt⟩
  · cases computed
theorem binding_origin (parent : Transcript) (shape : Shape) (initial final : Row) (sources : Vector (Oracle Stored))
    (world : World) (out : Bound) (computed : (run (binding parent shape initial final sources) world).run.1 = some out) :
    sources.val.head? = some out.first ∧ valid shape initial final sources out.first = true ∧
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources.val) world).run.1 = some out.keys.val ∧
      out.parent = append parent shape initial final out.keys := by
  unfold binding at computed
  cases firstAt : sources.val.head? with
  | none => simp only [firstAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some first =>
      simp only [firstAt] at computed
      split at computed
      · rename_i checked
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        cases keysAt : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources.val) world).run.1 with
        | none => simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
        | some keys =>
            simp only [keysAt] at computed
            split at computed
            · cases Option.some.inj computed
              exact ⟨rfl,checked,rfl,rfl⟩
            · cases computed
      · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire
