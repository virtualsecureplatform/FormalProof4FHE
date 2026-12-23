module
public import FormalProof4FHE.TFHE.PBSNarrowPrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (front turn)
open Narrow (sourceAt prepared Quality)
variable {ρ α : Type} [Fintype ρ] [Fintype α] [Nonempty α]
   (v : Exposure.Trace ρ) (F : RingTape → α → Space)
theorem head (hf : Light F) (hq : Quality F) : sourceAt (front v F) 0 := by
  refine ⟨α,inferInstance,inferInstance,fun _ => F,⟨fun _ => hf,?_⟩,fun _ => hq⟩
  intro R P hp
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun (_ : Exposure.Cell) => 𝔼 w, 𝔼 u, flag ((front v F).ok R w 0 ∧ P w (F R u)))
    (fun _ _ => Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
    (Finset.mem_univ (0 : Exposure.Cell)))
  simp only [Grouped.front,true_and,← Finset.univ_product_univ,Finset.expect_product]
  have hr (u : α) : (𝔼 z, 𝔼 w, flag (P (u,z) (F R w))) =
      𝔼 w, 𝔼 z, flag (P (u,z) (F R w)) := Finset.expect_comm _ _ _
  simp_rw [hr]
  rw [Finset.expect_comm (f := fun u w => 𝔼 z, flag (P (u,z) (F R w)))]
  refine Finset.expect_le_expect fun u _ => ?_
  rw [Finset.expect_comm (f := fun w z => flag (P (w,z) (F R u)))]
  refine Finset.expect_le_expect fun z _ => ?_
  simpa only [Fintype.expect_const] using (Finset.expect_le_expect (s := Finset.univ)
    (fun w _ => monoFlag (hp (u,z) (w,z) (F R u) (fun j h => by omega))))

omit [Nonempty α] in
theorem shift (j : ℕ) (h : sourceAt v j) : sourceAt (front v F) (j+1) := by
  obtain ⟨β,_,_,G,hg,hq⟩ := h
  refine ⟨β,inferInstance,inferInstance,G,⟨hg.1,?_⟩,hq⟩
  intro R P hp
  simp only [Grouped.front,← Finset.univ_product_univ,Finset.expect_product]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun u _ => hg.2 R (fun z => P (u,z)) ?_
  intro z z' x he
  apply hp
  rintro (_|i) hi
  · rfl
  exact he i (Nat.lt_of_succ_lt_succ hi)

variable (a : ℕ) (s : Finset Op)

theorem rotated (hf : Light F) (hq : Quality F) (hv : prepared v s) :
    prepared (front v F) (s.image (turn a)) := by
  intro q hmem
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hu,hw⟩ := hv p hp
  unfold Grouped.turn
  split
  next =>
    refine ⟨?_,head v F hf hq⟩
    change sourceAt (front v F) (if p.2 = a then 0 else p.2+1)
    split
    · exact head v F hf hq
    exact shift v F _ hw
  exact ⟨shift v F _ hu,shift v F _ hw⟩
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
