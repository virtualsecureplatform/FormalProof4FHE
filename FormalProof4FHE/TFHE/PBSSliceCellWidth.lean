module
public import FormalProof4FHE.TFHE.PBSSliceCellSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.SliceCell
open Double Triple.Dormant
section
variable {α β : Type} [Fintype α] [DecidableEq β]
def size (f : α → β) (x : α) := (Finset.univ.filter fun y => f y = f x).card

theorem size_pos (f : α → β) (x : α) : 0 < size f x :=
  Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem reciprocal (f : α → β) :
    (∑ x, (1:ℝ)/size f x) = (Finset.univ.image f).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  refine (Finset.sum_congr rfl ?_).trans
    (show ∑ _ ∈ Finset.univ.image f, (1:ℝ) = _ by simp)
  intro b hb
  let S := Finset.univ.filter fun x => f x = b
  have hn : 0 < S.card := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact size_pos f x
  refine (Finset.sum_congr rfl (g := fun _ => (1:ℝ)/S.card) ?_).trans ?_
  · intro x hx
    rw [size,(Finset.mem_filter.mp hx).2]
  change ∑ _ ∈ S, (1:ℝ)/S.card = 1
  rw [Finset.sum_const,nsmul_eq_mul]
  field_simp
end

variable (s : Setup stock) (p : Z) (u : Vector) (i : RoundIdx)

theorem width :
    (𝔼 w, (32:ℝ)/size (read s p u i) w) ≤ 2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have h := reciprocal (read s p u i)
  have hb := count s p u i
  simp only [show ∀ x : ℕ, (32:ℝ)/x = 32*(1/x) from fun x => by ring,
    ←Finset.mul_sum,h]
  have hc : ((Finset.univ.image (read s p u i)).card:ℝ) ≤ 4096 := by exact_mod_cast hb
  linarith only [hc]
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
