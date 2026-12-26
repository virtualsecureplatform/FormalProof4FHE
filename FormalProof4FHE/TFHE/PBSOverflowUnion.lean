module
public import FormalProof4FHE.TFHE.PBSOverflowImage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
variable {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [Fintype Y] [Nonempty Y] (ν : Measure X) [IsProbabilityMeasure ν]
variable (P : X → Prop) (f : X → Y) {a : ℝ}
omit [Nonempty Y]

theorem forward (g : Y → Y) (ha : 0 ≤ a) :
    excess ν P f a ≤ excess ν P (g ∘ f) a := by
  rw [iff_le]
  intro B
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((transfer ν P (g ∘ f) a (fun y => ∃ z, B z ∧ g z = y)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (image B g) ha) le_rfl))
  exact fun x h => ⟨h.1,f x,h.2,rfl⟩

theorem many {J : Type} (L : Finset J) (B : J → Y → Prop) (F : J → X → Y) (g : J → Y → Y)
    (ha : 0 ≤ a) (he : ∀ i ∈ L, ∀ x, P x → g i (F i x) = f x) :
    ν.real {x | P x ∧ ∃ i ∈ L, B i (F i x)} ≤
      a * (∑ i ∈ L, 𝔼 y, flag (B i y)) + excess ν P f a := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((transfer ν P f a (fun y => ∃ i ∈ L, ∃ z, B i z ∧ g i z = y)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (union L B g) ha) le_rfl))
  rintro x ⟨hx,i,hi,hb⟩
  exact ⟨hx,i,hi,F i x,hb,he i hi x hx⟩
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
