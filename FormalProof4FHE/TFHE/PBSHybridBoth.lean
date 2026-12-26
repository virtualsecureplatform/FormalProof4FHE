module
public import FormalProof4FHE.TFHE.PBSHybridPayment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

variable (os : List Op) (o : Op)
local notation "v" => logic (source bits) os

theorem paired (hd : 42 ≤ d) (ho : computed os o) (z y : Frame) :
    price t d bits rows os o z y ≤
      (μ).real (Set.ofPred (Paired.silent t z (second o z y))) +
      (μ).real (Set.ofPred (Paired.reject t (v o.1) (v o.2) d (z,second o z y))) := by
  let E (a : Merge.Key) := Paired.silent t z (second o z y) a ∨
    Paired.reject t (v o.1) (v o.2) d (z,second o z y) a
  have he : ((μ).prod ν).real {w | E w.1} =
      (μ).real (Set.ofPred (Paired.silent t z (second o z y)) ∪
        Set.ofPred (Paired.reject t (v o.1) (v o.2) d (z,second o z y))) :=
    (measurePreserving_fst.hasLaw.measureReal_eq (p := E) ((Set.to_countable _).measurableSet)).trans
      (by simp only [E, Set.ofPred_or])
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (he.le.trans (measureReal_union_le _ _))
  intro w h
  change event _ _ _ _ _ _ _ _ _ at h
  simp only [event,picked,required,ho.1,ho.2,ite_true] at h
  rcases h with hs | ⟨hk,_,ha,hb,hf⟩
  · exact Or.inl hs
  exact Or.inr ⟨hk,Radius.shrink (by decide) hd ha,Radius.shrink (by decide) hd hb,hf⟩

theorem quiet :
    (𝔼 z, 𝔼 y, (μ).real (Set.ofPred (Paired.silent t z (second o z y)))) ≤ 1/2^2075 := by
  by_cases h : o.1 = o.2
  · simp only [second,h,ite_true,Fintype.expect_const]
    exact Merge.quiet_keys rows t
  simp only [second,h,ite_false]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun y _ => Paired.quiet_keys rows t y)

theorem both {c : ℝ} (hd : 42 ≤ d) (ho : computed os o) (h : Margin.Limit d c) :
    average t d bits rows os o ≤ 1/2^2075 + (1/2^2075 + (1/2^236 + c)) := by
  refine (Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun y _ =>
    paired t d bits rows os o hd ho z y).trans ?_
  simp only [Finset.expect_add_distrib]
  refine add_le_add (quiet t rows o) ?_
  by_cases he : o.1 = o.2
  · simp only [second,he,ite_true,Fintype.expect_const]
    exact Margin.self_reference h rows t _
  simp only [second,he,ite_false]
  have hh := Margin.pair_reference h rows t (v o.1) (v o.2)
  rw [← Finset.univ_product_univ,Finset.expect_product] at hh
  exact hh
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
