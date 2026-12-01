module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning
@[expose] public section

/-! Native scalar/lane/half addresses agree with the coefficient-domain
extraction packing. The transport changes only the dimension spelling and
preserves the complete table, including every lane and the high half bit. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldKeySwitchMeaning (cipher address)

theorem bound (c lanes : ℕ) (position : MatrixFold.Cube (c+1)) (lane : Fin (2^lanes)) :
    2^lanes*(FlatMatrixFold.index (c+1) position).val+lane.val < 2*(2^(c+lanes)) := by
  have cell := (FlatMatrixFold.index (c+1) position).isLt
  have inside := lane.isLt
  have cellBound : (FlatMatrixFold.index (c+1) position).val < 2^c*2 := by simpa only [pow_succ] using cell
  have positive : 0 < 2^lanes := by positivity
  calc
    _ < 2^lanes*(2^c*2) := by nlinarith
    _ = 2*(2^(c+lanes)) := by rw [pow_add]; ring
def source (c lanes : ℕ) (words : List GoldWord) (size : words.length = 2*(2^(c+lanes))) :
    MatrixFold.Cube (c+1) → Fin (2^lanes) → Goldilocks :=
  fun position lane => goldValue (words[2^lanes*(FlatMatrixFold.index (c+1) position).val+lane.val]'(by
    rw [size]; exact bound c lanes position lane))
theorem index_transport (a b : ℕ) (equal : a = b) (position : MatrixFold.Cube a) :
    (FlatMatrixFold.index b (equal ▸ position)).val = (FlatMatrixFold.index a position).val := by
  cases equal
  rfl
theorem scalar_address (c lanes : ℕ) (position : MatrixFold.Cube (c+1)) (lane : Fin (2^lanes)) :
    let converted : MatrixFold.Cube (1+c) := Nat.add_comm c 1 ▸ position
    let coordinates := AccumulatorQuerySplit.cubeSplit c 1 converted
    address (2^(c+lanes)) coordinates.2.1 (PackedAccumulatorTrace.polynomial c lanes (coordinates.1,lane)) =
      2^lanes*(FlatMatrixFold.index (c+1) position).val+lane.val := by
  let converted : MatrixFold.Cube (1+c) := Nat.add_comm c 1 ▸ position
  let coordinates := AccumulatorQuerySplit.cubeSplit c 1 converted
  have rebuild : MonomialBitOrder.append coordinates.1 coordinates.2 = converted := by
    apply (AccumulatorQuerySplit.cubeSplit c 1).injective
    rw [AccumulatorQuerySplit.cubeSplit_append]
  have transported := index_transport (c+1) (1+c) (Nat.add_comm c 1) position
  change (FlatMatrixFold.index (1+c) converted).val = _ at transported
  rw [←rebuild,MonomialBitOrder.flat_append] at transported
  have bit : (FlatMatrixFold.index 1 coordinates.2).val = if coordinates.2.1 then 1 else 0 := by
    rcases coordinates.2 with ⟨half,empty⟩
    cases empty
    cases half <;> rfl
  rw [bit] at transported
  change address (2^(c+lanes)) coordinates.2.1 (PackedAccumulatorTrace.polynomial c lanes (coordinates.1,lane)) = _
  rw [address,PackedAccumulatorTrace.polynomial_val,←transported,pow_add]
  cases coordinates.2.1 <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring
theorem source_eq (c lanes : ℕ) (words : List GoldWord) (size : words.length = 2*(2^(c+lanes))) :
    source c lanes words size = KeySwitchExtraction.pack (c := c) (lanes := lanes) (cipher (2^(c+lanes)) words size) := by
  funext position lane
  unfold KeySwitchExtraction.pack QueryReindex.source AccumulatorEndpointSoundness.publicTable PackedAccumulatorTrace.endpoint
  unfold source cipher
  simp only [scalar_address,RingHom.id_apply]
theorem source_eq_native (c lanes : ℕ) (words : List GoldWord) (size : words.length = 2*(2^(c+lanes))) :
    source c lanes words size = fun position => NativeGoldPackedMeaning.value ⟨c+1,2^lanes,words⟩ (FlatMatrixFold.index (c+1) position).val := by
  funext position lane
  have inside : 2^lanes*(FlatMatrixFold.index (c+1) position).val+lane.val < words.length := by
    rw [size]
    exact bound _ _ _ _
  simp only [source,NativeGoldPackedMeaning.value,Nat.mul_comm (FlatMatrixFold.index (c+1) position).val (2^lanes),
    List.getElem?_eq_getElem inside,Option.getD_some]

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking
