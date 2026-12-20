module
public import FormalProof4FHE.TFHE.PBSNarrowPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (targets)
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s w : Finset Op) (a l : ℕ)

def regular (R : RingTape) (z : ρ) :=
  ∀ e ∈ s, e.2 < a → ¬thick v e.2 l R (v.get R z e.2)

theorem with_cut {h : ℕ} (ht : 54 ≤ l) (hu : w.card+2*l+2*(h+11) ≤ 2719)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a)
    (hs : orderedEdges s) (hn : s.Nonempty) (hd : ∀ p ∈ s, p.1 = a)
    (hv : ∀ p ∈ s, sourceAt v p.1 ∧ sourceAt v p.2) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ regular v s a l R z ∧ edgesum s (v.get R z) ∈ targets w (v.get R z))) ≤
      1/2^h := by
  obtain ⟨p,hp⟩ := hn
  have hl : lastAt s a := fun p hp => (hd p hp).le
  obtain ⟨α,_,_,F,hf,hq'⟩ := (show sourceAt v a from (hd p hp) ▸ (hv p hp).1)
  let P := fun R z x => regular v s a l R z ∧ applied s a (v.get R z) x ∈ targets w (v.get R z)
  have hi (i) : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤ 1/2^(h+11) := by
    rcases cases_at s a hs hl ⟨p,hp,hd p hp⟩ with ⟨hm,hj⟩|⟨b,hb⟩
    · refine le_trans ?_ (Tent.loop v a (F i) s w (hf.1 i) (by omega) hd hm hj)
      exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
        Finset.expect_le_expect fun _ _ => monoFlag fun h => ⟨h.1,h.2.2⟩
    let q := s.erase (a,b)
    have hq : q ⊆ s := Finset.erase_subset _ _
    have hk : orderedEdges q := fun e he => hs e (hq he)
    have hj : lastAt q a := fun e he => hl e (hq he)
    by_cases hx : ∀ e ∈ q, e = (a,a)
    · refine le_trans ?_ (Diagonal.neighbor v a b (F i) s w (hf.1 i) (by omega) hb hx)
      exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
        Finset.expect_le_expect fun _ _ => monoFlag fun h => ⟨h.1,h.2.2⟩
    push Not at hx
    obtain ⟨e,he,hne⟩ := hx
    rcases cases_at q a hk hj ⟨e,he,hd e (hq he)⟩ with ⟨_,h'⟩|⟨c,hc⟩
    · exact False.elim ((h' _ (Finset.mem_erase.mpr ⟨hne,he⟩)).ne (hd _ (hq he)))
    have hm := hq hc.1.1
    refine le_trans ?_ (neighbors v a b c l s w (F i) hs hl hb hc (hv _ hb.1.1).2
      (hv _ hm).2 (hq' i).fine hu)
    exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => monoFlag fun h =>
        ⟨h.1,h.2.1 _ hb.1.1 hb.1.2,h.2.1 _ hm hc.1.2,h.2.2⟩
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
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
