module
public import FormalProof4FHE.TFHE.PBSGroupedLoop
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s w : Finset Op) (a : ℕ)

theorem block {h : ℕ} (hu : w.card ≤ 2*h) (hc : w.card ≤ h+678)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a)
    (hs : orderedEdges s) (hn : s.Nonempty) (hd : ∀ p ∈ s, p.1 = a)
    (hv : ∀ p ∈ s, Available v p.1 ∧ Available v p.2) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ edgesum s (v.get R z) ∈ targets w (v.get R z))) ≤
      2^h/2^637 := by
  obtain ⟨p,hp⟩ := hn
  have hl : lastAt s a := fun p hp => (hd p hp).le
  obtain ⟨α,_,_,F,hf⟩ := (show Available v a from (hd p hp) ▸ (hv p hp).1)
  let P := fun R z x => applied s a (v.get R z) x ∈ targets w (v.get R z)
  have hi (i) : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤ 2^h/2^648 := by
    rcases cases_at s a hs hl ⟨p,hp,hd p hp⟩ with ⟨hm,hj⟩|⟨b,hb⟩
    · exact loop v a (F i) s w (hf.1 i) hc hd hm hj
    exact neighbor v a b (F i) s w hs hl hb (hv _ hb.1.1).2 (hf.1 i) hu
  have hh (R) : (𝔼 z, flag (v.ok R z a ∧ edgesum s (v.get R z) ∈ targets w (v.get R z))) ≤
      ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u)) := by
    refine le_trans ?_ (hf.2 R (P R) ?_)
    · simp only [P,applied,replace_eq,le_refl]
    intro z z' x hg h
    unfold P at h ⊢
    rwa [←Exposure.stable s a hs hl _ _ hg,←same w a hw he _ _ hg]
  refine (Finset.expect_le_expect fun R _ => hh R).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
