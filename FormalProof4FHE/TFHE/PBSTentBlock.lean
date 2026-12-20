module
public import FormalProof4FHE.TFHE.PBSTentLoop
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (targets)
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s w : Finset Op) (a l : ℕ)

def regular (R : RingTape) (z : ρ) :=
  ∀ e ∈ s, e.2 < a → ¬thick v e.2 l R (v.get R z e.2)

theorem with_cut {h : ℕ} (hu : w.card+l+2*(h+11) ≤ 2183)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a)
    (hs : orderedEdges s) (hn : s.Nonempty) (hd : ∀ p ∈ s, p.1 = a)
    (hv : ∀ p ∈ s, Available v p.1 ∧ Available v p.2) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ regular v s a l R z ∧ edgesum s (v.get R z) ∈ targets w (v.get R z))) ≤
      1/2^h := by
  obtain ⟨p,hp⟩ := hn
  have hl : lastAt s a := fun p hp => (hd p hp).le
  obtain ⟨α,_,_,F,hf⟩ := (show Available v a from (hd p hp) ▸ (hv p hp).1)
  let P := fun R z x => regular v s a l R z ∧ applied s a (v.get R z) x ∈ targets w (v.get R z)
  have hi (i) : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤ 1/2^(h+11) := by
    rcases cases_at s a hs hl ⟨p,hp,hd p hp⟩ with ⟨hm,hj⟩|⟨b,hb⟩
    · refine le_trans ?_ (loop v a (F i) s w (hf.1 i) (by omega) hd hm hj)
      exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
        Finset.expect_le_expect fun _ _ => monoFlag fun h => ⟨h.1,h.2.2⟩
    refine le_trans ?_ (neighbor v a b l (F i) s w hs hl hb (hv _ hb.1.1).2 (hf.1 i) hu)
    exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => monoFlag fun h => ⟨h.1,h.2.1 _ hb.1.1 hb.1.2,h.2.2⟩
  have hh (R) : (𝔼 z, flag (v.ok R z a ∧ regular v s a l R z ∧ edgesum s (v.get R z) ∈ targets w (v.get R z))) ≤
      ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u)) := by
    refine le_trans ?_ (hf.2 R (P R) ?_)
    · simp only [P,applied,replace_eq,le_refl]
    intro z z' x hg h
    unfold P at h ⊢
    rw [←Exposure.stable s a hs hl _ _ hg,←Grouped.same w a hw he _ _ hg]
    refine ⟨fun e he hl => ?_,h.2⟩
    rw [←hg _ hl]
    exact h.1 e he hl
  refine (Finset.expect_le_expect fun R _ => hh R).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [pow_add]
  exact le_of_eq (by ring)
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
