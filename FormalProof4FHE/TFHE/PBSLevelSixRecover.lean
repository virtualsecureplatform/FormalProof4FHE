module
public import FormalProof4FHE.TFHE.PBSLevelSixWide
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)


theorem spell (hv : ∀ j, q j = point (a * v j)) :
    ∀ j, twice q j = Rotor.point (lower a * (lower ∘ v) j) := by
  intro j
  rw [twice,hv,times]
  rfl

theorem not_useful (h : ¬ useful q) (ha : odd a) (hc : 45 ≤ (places q (point a)).card)
    (hv : ∀ j, q j = point (a * v j)) :
    twice q ∈ wide n ∨ twice q ∈ Arc.rare n := by
  have he := spell q a v hv
  by_cases hr : Rotor.rich (twice q)
  · left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(lower a,lower ∘ v),?_,funext fun j => (he j).symm⟩,hr⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,sparse q a v h ha hc hv⟩⟩
  right
  have hx := parity a ha
  have hh : 31 ≤ (places (twice q) (Rotor.point (lower a))).card :=
    (by decide : 31 ≤ 45).trans (hc.trans (copies q a))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(lower a,lower ∘ v),?_,funext fun j => (he j).symm⟩,
    Rotor.point (lower a),Arc.not_low _ hx,hh⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Arc.small _ _ _ hr hx hh he⟩⟩
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
