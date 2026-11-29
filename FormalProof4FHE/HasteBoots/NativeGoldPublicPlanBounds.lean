module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
@[expose] public section

/-! The original public-input constructor supplies the monomial plan's
degree and exact rotation count, without an independent plan certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds
open NativeGoldPbsPublicInputs

theorem plan (n : NativeUsizeMessage.Usize) (mask : List NativeFieldRepresentation.GoldWord) (out : Plan)
    (computed : NativeGoldPbsPublicInputs.plan n mask = some out) : out.n = n ∧ out.rotations.length = mask.length := by
  unfold NativeGoldPbsPublicInputs.plan at computed
  obtain ⟨twice,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨rotations,rotated,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest
  · obtain ⟨padded,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    exact ⟨rfl,switches_length _ _ _ rotated⟩

theorem build (config : NativeGoldPbsSetupWire.Config) (statement : NativeGoldPbsSetupWire.Statement) (out : Output)
    (computed : NativeGoldPbsPublicInputs.build config statement = some out) :
    out.plan.n = config.n ∧ out.plan.rotations.length = config.lwe.val := by
  have original := build_spec config statement out computed
  have planned := plan config.n out.mask out.plan original.2.2.2.2.1
  refine ⟨planned.1,?_⟩
  rw [planned.2,original.2.2.2.1,List.length_map,List.length_zip,original.1,original.2.1,Nat.min_self]

end FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds
