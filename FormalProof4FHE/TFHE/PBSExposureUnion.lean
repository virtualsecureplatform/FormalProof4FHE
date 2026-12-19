module
public import FormalProof4FHE.TFHE.PBSExposureRelation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 1024
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Trace ρ) (s : Finset Op) (e : Op)
  (E : RingTape → ρ → Prop)

/-- Charge only subsets containing the current edge. Empty prefixes
and loops are both allowed. -/
theorem union_bound (hs : orderedEdges (insert e s))
    (hv : ∀ p ∈ insert e s, Available v p.1 ∧ Available v p.2)
    (he : ∀ R z, E R z → ∀ p ∈ insert e s, v.ok R z p.1)
    (hd : ∀ R z, E R z → ∃ t ⊆ s, edgesum (insert e t) (v.get R z) = 0) :
    (𝔼 R, 𝔼 z, flag (E R z)) ≤ 2^s.card / 2^299 := by
  let T := s.powerset
  let P := fun (i : ↥T) R z => E R z ∧ edgesum (insert e i.val) (v.get R z) = 0
  have hp (i : ↥T) : (𝔼 R, 𝔼 z, flag (P i R z)) ≤ 1/2^299 := by
    have hi : insert e i.val ⊆ insert e s :=
      Finset.insert_subset_insert e (Finset.mem_powerset.mp i.property)
    exact relation v _ (fun p h => hs p (hi h)) (Finset.insert_nonempty _ _)
      (fun p h => hv p (hi h)) E (fun R z h p h₁ => he R z h p (hi h₁))
  refine le_trans (b := 𝔼 R, 𝔼 z, ∑ i, flag (P i R z)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      le_trans (monoFlag ?_) (union_flags _)
    intro h
    obtain ⟨t,ht,hu⟩ := hd R z h
    exact ⟨⟨t,Finset.mem_powerset.mpr ht⟩,h,hu⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ => hp i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    show T.card = 2^s.card from Finset.card_powerset _,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
