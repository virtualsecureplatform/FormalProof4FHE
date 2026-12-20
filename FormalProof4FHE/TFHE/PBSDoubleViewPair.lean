module
public import FormalProof4FHE.TFHE.PBSDoubleViewFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {ρ α β : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Fintype β]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (R : RingTape) (x x' : Space) (s w : Finset Op)

open Grouped (targets)
variable [Nonempty α] (F : RingTape → α → Space)
set_option exponentiation.threshold 8192

theorem ordered (hb : witnessAt s a b) (hc : witnessAt (s.erase (a,b)) a c) :
    c < b := by
  obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hc.1.1
  exact lt_of_le_of_ne (hb.2 c ⟨hin,hc.1.2⟩) (fun h => hne (congrArg (Prod.mk a) h))

/-- After differencing, the target at the two newest older
neighbors only involves registers strictly preceding both of them. -/
theorem neighbors (hs : orderedEdges s) (hl : lastAt s a)
    (hb : witnessAt s a b) (hc : witnessAt (s.erase (a,b)) a c)
    (h₁ : Available v b) (h₂ : Available v c) (hf : Light F)
    {h : ℕ} (hu : w.card+2*t+2*h ≤ 2576) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ retains v b t R z ∧ retains v c t R z ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 1/2^h := by
  let q := s.erase (a,b)
  let B := fun R x x' z => rest q a c (v.get R z) x x'
  have hk : q ⊆ s := Finset.erase_subset _ _
  have hm : orderedEdges q := fun e he => hs e (hk he)
  have hn : lastAt q a := fun e he => hl e (hk he)
  have he : ∀ R x x' z z', (∀ j < c, v.get R z j = v.get R z' j) →
      B R x x' z = B R x x' z' :=
    fun R x x' z z' hh => stable_rest q a c hm hn hc _ _ hh x x'
  apply le_of_sq_le_sq _ (by positivity)
  refine (first v a b c t s w F hb.1.2).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 2^w.card))
    (price t hu)
  refine le_trans ?_ (mean v b c t F h₁ h₂ (ordered a b c s hb hc) hf B he)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
    Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun j _ => monoFlag ?_
  rintro ⟨hg,hb',hc',h⟩
  refine ⟨hg,hb',hc',?_⟩
  rw [split_at s a b hb,split_at s a b hb,split_at _ a c hc,split_at _ a c hc] at h
  unfold diff B rest q
  rw [sub_add_sub_comm,sub_add_sub_comm,h,sub_self]
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
