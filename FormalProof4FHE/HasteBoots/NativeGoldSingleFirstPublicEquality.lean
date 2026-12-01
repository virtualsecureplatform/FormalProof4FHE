module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning
@[expose] public section

/-! The returned native public EQ uses exactly the stored equality points
and row-major mixing coefficients of the initialized special first phase.
Only the actual tail matrices fold this source. The coordinate adapter
retains each original coordinate and derives its bound from tail length. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldSingleFirstMeaning (equalityPoints)
open NativeGoldPackedMeaning (pairValue)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def onTail (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine) (points : List (List GoldWord))
    (count : points.length = shape.width.val) (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1)
    (tailSize : machine.state.tail.length = shape.numVariables.val-1) :
    Fin shape.width.val → Fin (machine.state.tail.map (pairValue shape.width.val)).length → Goldilocks :=
  fun point coordinate => equalityPoints shape points count widths point
    ⟨coordinate.val,by have bound := coordinate.isLt; simpa only [List.length_map,tailSize] using bound⟩

def Contract (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine) (claim : Subclaim) : Prop :=
  ∃ draw first initialClaim points, ∃ facts : NativeGoldSingleFirstData.Facts world shape proof machine draw first initialClaim points,
    claim.equality.map goldValue = List.ofFn
      (FlatMatrixFold.foldAll (machine.state.tail.map (pairValue shape.width.val))
        (PackedPublicEquality.nativeMixedTable
          (onTail shape machine points facts.equalityCount facts.equalityWidths facts.tailSize)
          (NativeGoldPackedFirstReduction.mixingValue shape.width.val machine.state.mixing facts.mixingSize)))

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (claim : Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished [claim]) :
    Contract world shape proof (execute shape proof fuel (initial parent shape proof) world).1.inner claim := by
  obtain ⟨_,_,_,draw,first,initialClaim,points,facts⟩ := NativeGoldSingleFirstData.initialized parent shape proof fuel world [claim] finished
  obtain ⟨geometry,original,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid parent shape proof fuel world [claim] finished
  obtain ⟨oldPoints,oldAt,pointCount,pointWidths,mixingSize,meaning⟩ :=
    NativeGoldSinglePublicEquality.contract_factor shape proof geometry _ original claim contract valid
  have same := (List.cons.inj (oldAt.symm.trans facts.equalities)).1
  subst oldPoints
  have pointSame : (fun index => NativeGoldPackedPublicEqualityMeaning.pointValues shape.width.val
      (execute shape proof fuel (initial parent shape proof) world).1.inner.state.tail
      (NativeGoldPackedZeroPublicFactor.pointWords shape.width.val
        (execute shape proof fuel (initial parent shape proof) world).1.inner.state.tail.length points pointCount pointWidths index)) =
      onTail shape (execute shape proof fuel (initial parent shape proof) world).1.inner points facts.equalityCount facts.equalityWidths facts.tailSize := by
    funext point coordinate
    rfl
  have mixingSame : (fun row column => goldValue (NativeGoldPackedZeroPublicFactor.mixingWords shape.width.val
      (execute shape proof fuel (initial parent shape proof) world).1.inner.state.mixing mixingSize row column)) =
      NativeGoldPackedFirstReduction.mixingValue shape.width.val
        (execute shape proof fuel (initial parent shape proof) world).1.inner.state.mixing facts.mixingSize :=
    (NativeGoldSingleFirstMeaning.mixing_getters _ _ facts.mixingSize).symm
  rw [pointSame,mixingSame] at meaning
  exact ⟨draw,first,initialClaim,points,facts,meaning⟩

end FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality
