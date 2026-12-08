module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def openingFailure (dummy : Digest) (e : Tape × World) : Prop :=
  (∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e n)) ∨
    wrongSingle ctx key decode a dummy e ∨ wrongBatch ctx key decode a dummy e

def openingRemainder (coins : Measure Tape) (dummy : Digest) : ENNReal :=
  (∫⁻ t, ⨆ n, externalRootCharge ctx key decode a dummy t n ∂coins) +
    ((∑' n, ∑' k, ∫⁻ t, ∫⁻ w, receiptCharge ctx key decode a (t,w) n k ∂law ∂coins) +
    ((∑' n, ∑' k, ∫⁻ t, ∫⁻ w, singleReceiptCharge ctx key decode a (t,w) n k ∂law ∂coins) +
    openingRate * ∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂(coins.prod law)))

private theorem receipt_union {μ : Measure (Tape × World)} (event : Tape × World → ℕ → ℕ → Prop)
    (charge : ℕ → ℕ → ENNReal) (bounded : ∀ n k, μ {e | event e n k} ≤ charge n k) :
    μ {e | ∃ n k, event e n k} ≤ ∑' n, ∑' k, charge n k := by
  rw [show {e | ∃ n k, event e n k} = ⋃ n, ⋃ k, {e | event e n k} by ext; simp]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun n =>
    (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (bounded n))))

theorem opening_failure_subset (dummy : Digest) :
    {e | openingFailure ctx key decode a dummy e} ⊆
      {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e n)} ∪
      ({e | ∃ n k, singleEarlyAt ctx key decode a e n k ∨ earlyReceiptAt ctx key decode a e n k} ∪
        openingHits ctx key decode a dummy) := by
  have hit (e n k) (kind : OpeningKind) (role : Fin 4)
      (h : e ∈ openingHit ctx key decode a kind role n k dummy) : e ∈ openingHits ctx key decode a dummy :=
    Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨(kind,role),h⟩⟩⟩
  rintro e (bad | ⟨horizon,role,profile,⟨w⟩⟩ | ⟨horizon,role,profile,⟨w⟩⟩)
  · exact Or.inl bad
  · rcases wrong_single_origin ctx key decode a e horizon role dummy profile w with h | ⟨n,_,k,h⟩ | ⟨n,_,k,h⟩
    · exact Or.inl ⟨horizon,h⟩
    · exact Or.inr (Or.inl ⟨n,k,Or.inl h⟩)
    · exact Or.inr (Or.inr (hit e n k .single role h))
  · rcases wrong_batch_origin ctx key decode a e horizon role dummy profile w with h | ⟨n,_,k,h⟩ | ⟨n,_,k,h⟩
    · exact Or.inl ⟨horizon,h⟩
    · exact Or.inr (Or.inl ⟨n,k,Or.inr h⟩)
    · exact Or.inr (Or.inr (hit e n k .batch role h))

/-- All four roles and both opening modes share the same paid work and root event. -/
theorem external_opening_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | openingFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle (setup ctx key decode) a μ +
      openingRemainder ctx key decode a coins dummy := by
  intro μ
  let root := {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e n)}
  let batch := {e | ∃ n k, earlyReceiptAt ctx key decode a e n k}
  let single := {e | ∃ n k, singleEarlyAt ctx key decode a e n k}
  let hits := openingHits ctx key decode a dummy
  have cover : {e | openingFailure ctx key decode a dummy e} ⊆ root ∪ (batch ∪ (single ∪ hits)) := by
    intro e h
    rcases opening_failure_subset ctx key decode a dummy h with h | ⟨n,k,h | h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨n,k,h⟩))
    · exact Or.inr (Or.inl ⟨n,k,h⟩)
    · exact Or.inr (Or.inr (Or.inr h))
  apply ((measure_mono cover).trans (measure_union_le _ _)).trans
  have hb := receipt_union _ _ (external_receipt_bound ctx key decode a coins)
  have hs := receipt_union _ _ (single_receipt_bound ctx key decode a coins)
  have both := (measure_union_le single hits).trans (add_le_add hs (opening_hits_lifetime ctx key decode a coins dummy))
  have all := (measure_union_le batch (single ∪ hits)).trans (add_le_add hb both)
  apply (add_le_add (external_root_bound ctx key decode a coins dummy) all).trans_eq
  unfold openingRemainder
  ac_rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
