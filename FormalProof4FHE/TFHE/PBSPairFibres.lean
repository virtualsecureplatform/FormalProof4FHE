module
public import FormalProof4FHE.TFHE.PBSPairSigns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- Counting ordered pairs with the same image. -/
abbrev Equal (f : α → β) := Σ z, ({x // f x = z} × {x // f x = z})

theorem fibres (f : α → β) :
    (Fintype.card α)^2 ≤ Fintype.card β * Fintype.card (Equal f) := by
  let n := fun z => Fintype.card {x // f x = z}
  have hc : Fintype.card α = ∑ z, n z :=
    (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm.trans Fintype.card_sigma
  have he : Fintype.card (Equal f) = ∑ z, n z^2 := by
    simp only [Equal,Fintype.card_sigma,Fintype.card_prod,n,sq]
  rw [hc,he]
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : β => (1:ℕ)) n

theorem codes (f : α → β) (g : α → α → γ)
    (hg : ∀ x y u v, f x = f y → f u = f v → g x y = g u v → x = u ∧ y = v) :
    (Fintype.card α)^2 ≤ Fintype.card β * Fintype.card γ := by
  let h : Equal f → γ := fun w => g w.2.1.val w.2.2.val
  refine (fibres f).trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective h ?_))
  rintro ⟨i,⟨x,hx⟩,⟨y,hy⟩⟩ ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩ he
  obtain ⟨rfl,rfl⟩ := hg x y u v (hx.trans hy.symm) (hu.trans hv.symm) he
  subst i
  subst j
  rfl
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
