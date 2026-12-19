module
public import FormalProof4FHE.TFHE.PBSNetworkRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
set_option exponentiation.threshold 2100

/-- The injectivity test uses a bit at every coefficient, even with
the two transform errors and the resulting 34-unit perturbation. -/
theorem flat {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (Flat (f a))) ≤ 1 / 2^1024 := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Fin 2 => hg (fun j => 256 * (y j).val)
  apply perm_bound _ e
  intro a
  refine (Five.unique_bound _ ?_).trans ?_
  · intro y z hy hz
    funext i
    apply Fin.ext
    obtain ⟨δ, hδ, hv⟩ := he y a i
    obtain ⟨ε, hε, hw⟩ := he z a i
    have h1 := hy i
    have h2 := hz i
    rw [abs_le] at hδ hε
    norm_num [Int.ModEq] at hv hw
    omega
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
