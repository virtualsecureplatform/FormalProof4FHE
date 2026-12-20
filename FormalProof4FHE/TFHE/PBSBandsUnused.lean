module
public import FormalProof4FHE.TFHE.PBSBandsPrograms
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable (n : ℕ) (os : List Op)
local notation "G" => List.toFinset (graph n os)

/-- Number of gate outputs never used as operands inside this list. -/
def unused :=
  (Finset.Ico (n+1) (n+1+os.length) \ ((G).image Prod.fst ∪ (G).image Prod.snd))

theorem used (a : ℕ) :
    (Rooted.later n a os.length).card ≤ (unused n os).card + 2*(Rooted.above G a).card := by
  let v := Rooted.above G a
  have hs : Rooted.later n a os.length ⊆ unused n os ∪ (v.image Prod.fst ∪ v.image Prod.snd) := by
    intro u hu
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hu
    have hm := max_le_iff.mp hl
    by_cases h : u ∈ (G).image Prod.fst ∪ (G).image Prod.snd
    · refine Finset.mem_union_right _ (Finset.mem_union.mpr ?_)
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        exact Or.inl (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hm.2⟩,rfl⟩)
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      have he := (Chronology.graph_ok n os p (List.mem_toFinset.mp hp)).1
      exact Or.inr (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hm.2.trans he⟩,rfl⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hm.1,hr⟩,h⟩)
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    le_rfl ?_))
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem profile {k b : ℕ} (h : os.length + (unused n os).card ≤ b) :
    Frontier.fits G k b := by
  apply Frontier.regular
  intro a _
  have ht := Rooted.produced n os a
  have hu := used n os a
  obtain ⟨hl,hg⟩ := Rooted.split G a
  have hn := List.toFinset_card_le (graph n os)
  rw [Chronology.graph_length] at hn
  omega
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
