module
public import FormalProof4FHE.TFHE.PBSOpeningTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Strata
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (many targets)
open Narrow (retains thick sourceAt Fine)
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (s w : Finset Op) (F : RingTape → α → Space)
set_option exponentiation.threshold 8192

/-- Conditional probability for the newest endpoint, with an explicit cutoff
on each of its two latest distinct earlier neighbors. -/
def chance (R : RingTape) (z : ρ) : ℝ :=
  𝔼 u, flag (v.ok R z a ∧ retains v b t R z ∧ retains v c t R z ∧
    applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))

omit [Nonempty ρ] in
theorem second (hb : b < a) :
    (𝔼 R, 𝔼 z, (chance v a b c t s w F R z)^2) ≤
    2^w.card * 𝔼 R, 𝔼 z, 𝔼 u, 𝔼 j, flag (v.ok R z b ∧ retains v b t R z ∧ retains v c t R z ∧
      applied s a (v.get R z) (F R u) = applied s a (v.get R z) (F R j)) := by
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro R _
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro z _
  unfold chance
  by_cases h : v.ok R z a ∧ retains v b t R z ∧ retains v c t R z
  · simp only [h.1,h.2.1,h.2.2,v.earlier R z a b hb h.1,true_and]
    refine (many (targets w (v.get R z)) (fun u => applied s a (v.get R z) (F R u))).trans ?_
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _) (Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => flag_nonneg _)
  have hh : ∀ P, ¬(v.ok R z a ∧ retains v b t R z ∧ retains v c t R z ∧ P) :=
    fun _ hu => h ⟨hu.1,hu.2.1,hu.2.2.1⟩
  simp only [flag_false (hh _),Fintype.expect_const]
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _)

/-- Keep the square inside the average over earlier histories. -/
theorem neighbors (hs : orderedEdges s) (hl : lastAt s a)
    (hb : witnessAt s a b) (hc : witnessAt (s.erase (a,b)) a c)
    (h₁ : sourceAt v b) (h₂ : sourceAt v c) (hf : Narrow.Fine F) :
    (𝔼 R, 𝔼 z, (chance v a b c t s w F R z)^2) ≤
      2^w.card * ((2^(t+1))^2 * (1/2^2721)) := by
  let q := s.erase (a,b)
  let B := fun R x x' z => rest q a c (v.get R z) x x'
  have hk : q ⊆ s := Finset.erase_subset _ _
  have hm : orderedEdges q := fun e he => hs e (hk he)
  have hn : lastAt q a := fun e he => hl e (hk he)
  have he : ∀ R x x' z z', (∀ j < c, v.get R z j = v.get R z' j) →
      B R x x' z = B R x x' z' :=
    fun R x x' z z' hh => stable_rest q a c hm hn hc _ _ hh x x'
  refine (second v a b c t s w F hb.1.2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (Narrow.mean v b c t F h₁ h₂ (DoubleView.ordered a b c s hb hc) hf B he)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
    Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun j _ => monoFlag ?_
  rintro ⟨hg,hb',hc',h⟩
  refine ⟨hg,hb',hc',?_⟩
  rw [split_at s a b hb,split_at s a b hb,split_at _ a c hc,split_at _ a c hc] at h
  unfold DoubleView.diff B rest q
  rw [sub_add_sub_comm,sub_add_sub_comm,h,sub_self]
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
