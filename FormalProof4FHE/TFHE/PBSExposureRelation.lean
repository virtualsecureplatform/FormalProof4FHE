module
public import FormalProof4FHE.TFHE.PBSExposureCut
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Trace ρ) (s : Finset Op)
  (a b : ℕ)

theorem neighbor (hs : orderedEdges s) (hl : lastAt s a) (hb : witnessAt s a b)
    (ha : Available v a) (hv : Available v b) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ edgesum s (v.get R z) = 0)) ≤ 1/2^637 := by
  let P := fun R z x => applied s a (v.get R z) x = 0
  let Q := fun R z x x' y => label x y - label x' y + rest s a b (v.get R z) x x' = 0
  have hm : (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤ 1/2^637 := by
    apply two v a b P Q hb.1.2 ha hv
    · intro R z z' x he h
      exact (stable s a hs hl _ _ he x).symm.trans h
    · intro R z x x' h₁ h₂
      unfold P at h₁ h₂
      rw [split_at s a b hb] at h₁ h₂
      unfold Q rest
      rw [sub_add_sub_comm,h₁,h₂,sub_self]
    · intro R z z' x x' y he h
      unfold Q at h ⊢
      rwa [← stable_rest s a b hs hl hb _ _ he]
    intro R z x x' y y' h₁ h₂
    unfold Q at h₁ h₂
    unfold rect
    have he := congrArg₂ (· - ·) h₁ h₂
    rw [add_sub_add_right_eq_sub,sub_self] at he
    refine Eq.trans ?_ he
    abel
  simpa only [P,applied,replace_eq] using hm

theorem self (hs : orderedEdges s) (h₁ : (a,a) ∈ s) (hl : ∀ e ∈ s.erase (a,a), e.1 < a)
    (ha : Available v a) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ edgesum s (v.get R z) = 0)) ≤ 1/2^637 := by
  let m := fun R z => -edgesum (s.erase (a,a)) (v.get R z)
  have he : orderedEdges (s.erase (a,a)) :=
    fun e h => hs e (Finset.mem_erase.mp h).2
  refine le_trans ?_ (Exposure.loop v a ha m (fun _ _ _ h =>
    congrArg Neg.neg (congruent _ a he hl _ _ h)))
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
    monoFlag fun h => ⟨h.1,?_⟩
  have hh := h.2
  unfold edgesum at hh
  rw [←Finset.add_sum_erase _ _ h₁] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem relation (hs : orderedEdges s) (h : s.Nonempty)
    (hv : ∀ e ∈ s, Available v e.1 ∧ Available v e.2) (E : RingTape → ρ → Prop)
    (he : ∀ R z, E R z → ∀ e ∈ s, v.ok R z e.1) :
    (𝔼 R, 𝔼 z, flag (E R z ∧ edgesum s (v.get R z) = 0)) ≤ 1/2^637 := by
  obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst h
  refine le_trans (b := 𝔼 R, 𝔼 z, flag (v.ok R z p.1 ∧ edgesum s (v.get R z) = 0)) ?_ ?_
  · exact Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      monoFlag fun hh => ⟨he R z hh.1 p hp,hh.2⟩
  rcases cases_at s p.1 hs hl ⟨p,hp,rfl⟩ with ⟨h₁,h₂⟩|⟨j,hj⟩
  · exact Exposure.self v s _ hs h₁ h₂ (hv _ hp).1
  exact neighbor v s p.1 j hs hl hj (hv _ hp).1 (hv _ hj.1.1).2
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
