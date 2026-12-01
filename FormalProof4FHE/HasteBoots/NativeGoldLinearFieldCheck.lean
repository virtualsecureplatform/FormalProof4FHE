module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixLayout
@[expose] public section

/-! The native checked residuals are the exact field linear combinations of
original received rows. Lazy words retain their raw getters; missing entries
are not accepted merely because the analysis getter has a zero default. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck
open NativeGoldLinearWire (Proof Relations)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
noncomputable section

def value (proof : Proof) (source lane : ℕ) : Goldilocks :=
  goldValue ((proof.values.val[source]?.bind (fun row => row.val[lane]?)).getD 0)

theorem value_row (proof : Proof) (source : ℕ) (row : NativeLookupRequestWire.Row)
    (found : proof.values.val[source]? = some row) (lane : ℕ) :
    value proof source lane = goldValue (row.val[lane]?.getD 0) := by
  simp only [value,found,Option.bind_some]

private theorem words_evaluate (proof : Proof) (width : ℕ) (lane : Fin width)
    {terms : List (GoldWord × NativeUsizeMessage.Usize)} {words : List GoldWord}
    (reads : List.Forall₂ (fun term word => ∃ row, proof.values.val[term.2.val]? = some row ∧ row.val[lane.val]? = some word) terms words) :
    PackedLinear.evaluate (terms.map (fun term => (goldValue term.1,term.2.val)))
        (fun source => fun lane : Fin width => value proof source lane.val) lane =
      ((terms.zip words).map (fun term => goldValue term.1.1*goldValue term.2)).sum := by
  induction reads with
  | nil => simp [PackedLinear.evaluate]
  | @cons term word terms words head tail ih =>
    obtain ⟨row,found,atLane⟩ := head
    have exactValue : value proof term.2.val lane.val = goldValue word := by simp only [value,found,Option.bind_some,atLane,Option.getD_some]
    change goldValue term.1 * value proof term.2.val lane.val +
      PackedLinear.evaluate (terms.map (fun term => (goldValue term.1,term.2.val))) (fun source => fun lane : Fin width => value proof source lane.val) lane =
      goldValue term.1 * goldValue word + ((terms.zip words).map (fun term => goldValue term.1.1*goldValue term.2)).sum
    rw [exactValue,ih]

theorem checked (width : NativeUsizeMessage.Usize) (relations : Relations) (proof : Proof)
    (accepted : NativeGoldLinearWire.check width relations proof = true) :
    ∀ relation ∈ NativeGoldRadixLayout.relationValues relations,
      PackedLinear.evaluate relation (fun source => fun lane : Fin width.val => value proof source lane.val) = 0 := by
  intro relation member
  obtain ⟨raw,present,rfl⟩ := List.mem_map.mp member
  funext lane
  obtain ⟨words,reads,zero⟩ := NativeGoldLinearWire.check_field width relations proof accepted raw present lane.val lane.isLt
  exact (words_evaluate proof width.val lane reads).trans zero

theorem evaluate_indices {count width : ℕ} (relation : PackedLinear.Relation Goldilocks (Fin count))
    (values : ℕ → Fin width → Goldilocks) :
    PackedLinear.evaluate (relation.map (fun term => (term.1,term.2.val))) values =
      PackedLinear.evaluate relation (fun index => values index.val) := by
  simp only [PackedLinear.evaluate,List.map_map,Function.comp_def]

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck
