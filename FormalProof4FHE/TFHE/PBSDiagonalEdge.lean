module
public import FormalProof4FHE.TFHE.PBSDiagonalUniform
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (targets)
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α]
  (v : Exposure.Trace ρ) (a b : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)

theorem shape (hb : witnessAt s a b) (hn : ∀ e ∈ s.erase (a,b), e = (a,a)) :
    ∃ loop, ∀ f x, applied s a f x = mark loop x (f b) := by
  by_cases hm : (a,a) ∈ s.erase (a,b)
  · have he : s.erase (a,b) = {(a,a)} := Finset.Subset.antisymm
      (fun e he => Finset.mem_singleton.mpr (hn _ he)) (Finset.singleton_subset_iff.mpr hm)
    refine ⟨true,fun f x => ?_⟩
    rw [split_at s a b hb,he]
    simp only [mark,applied,edgesum,Finset.sum_singleton,replaceAt,ite_true]
  have he : s.erase (a,b) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => hm (hn e he ▸ he)
  refine ⟨false,fun f x => ?_⟩
  rw [split_at s a b hb,he]
  simp [mark,applied,edgesum]

theorem neighbor (hf : Light F) {h : ℕ} (hc : w.card+2*h ≤ 2612)
    (hb : witnessAt s a b) (hn : ∀ e ∈ s.erase (a,b), e = (a,a)) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 1/2^h := by
  obtain ⟨loop,he⟩ := shape a b s hb hn
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ => le_trans ?_
    (point F loop hf w (fun R => v.get R z) b hc)
  simp only [he]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => monoFlag And.right
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
