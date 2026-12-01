module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs
public import FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery
@[expose] public section

/-! Actual initialized single equality points are the output of their
original base-field collector in contiguous native row order. The existing
missed-slice witness is an event on that exact vector, not a resampled or
extension-field point. No independence of adaptive transcript coins is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldSingleEqualityData (Facts address)
open NativeGoldSingleFirstMeaning (equalityPoints)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
noncomputable section

theorem stored_points (world : World) (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine)
    (draw : Draw) (points : List (List GoldWord)) (facts : Facts world parent shape machine draw points) :
    equalityPoints shape points facts.count facts.widths = NativeGoldEqualityVectorLaw.points shape.width.val (shape.numVariables.val-1)
      (fun index => (draw.coefficients.values[index.val]?.getD 0 : Goldilocks)) := by
  funext point coordinate
  unfold equalityPoints
  rw [NativeGoldSingleEqualityData.original_coordinate world parent shape machine draw points facts point coordinate,
    NativeGoldEqualityVectorLaw.points_apply,←NativeGoldSingleEqualityData.address_eq]
  have bound : (address point coordinate).val < draw.coefficients.values.length := by
    rw [facts.sampleSize]
    exact (address point coordinate).isLt
  rw [List.getElem?_eq_getElem bound,Option.getD_some]
  change ((NativePrimeRequest.goldWord (draw.coefficients.values[(address point coordinate).val])).val : Goldilocks) = _
  rw [(facts.canonical _ (List.getElem_mem bound)).1]

def slices (shape : Shape) (admitted : Admitted shape)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) :
    Bool × Fin shape.width.val → PackedZeroEquality.Cell (shape.numVariables.val-1) → Goldilocks :=
  fun selected => NativeGoldSingleEqualityDetection.slice shape admitted
    (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source) selected.1 selected.2

theorem miss_event (shape : Shape) (admitted : Admitted shape) (points : List (List GoldWord))
    (count : points.length = shape.width.val) (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks)
    (miss : NativeGoldSingleZeroRecovery.EqualityMiss shape admitted points count widths source) :
    NativeGoldEqualityVectorLaw.Miss (slices shape admitted source) (equalityPoints shape points count widths) := by
  obtain ⟨bit,lane,nonzero,_,_,zero⟩ := miss
  exact ⟨(bit,lane),nonzero,zero⟩

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ draw points, ∃ facts : Facts world parent shape (execute shape proof fuel (initial parent shape proof) world).1.inner draw points,
      NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase draw.request) draw.request.count.val draw.coefficients world
        (execute shape proof fuel (initial parent shape proof) world).2 ∧
      ∃ budget, NativeGoldEqualityVectorLaw.values shape.width.val (shape.numVariables.val-1) budget (fieldPhase draw.request) world =
        some (equalityPoints shape points facts.count facts.widths) := by
  obtain ⟨draw,points,facts⟩ := NativeGoldSingleEqualityData.initialized parent shape proof fuel world output finished
  obtain ⟨source,complete⟩ := NativeGoldSingleFieldLogs.draw world parent shape proof fuel draw facts.member
  obtain ⟨budget,sampled⟩ := NativeFieldCollectorLogs.values source complete
  rw [facts.header.2.2.2] at sampled
  refine ⟨draw,points,facts,source,budget,?_⟩
  unfold NativeGoldEqualityVectorLaw.values
  rw [sampled]
  exact congrArg some (stored_points world parent shape _ draw points facts).symm

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues
