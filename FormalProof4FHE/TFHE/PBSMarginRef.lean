module
public import FormalProof4FHE.TFHE.PBSMarginScope
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Merge (Frame Key)
set_option exponentiation.threshold 8192
variable {d : ℕ} {c : ℝ} (L : Limit d c) (laws : RowLaws stock)
  (t : Twiddles) (z w : Frame) (i j : Bool)
local notation "μ" => Merge.keys laws
include L

theorem fixed_rotation :
    (μ).real (Set.ofPred (Mixed.rotated t z w i j d)) ≤ c := by
  rw [Merge.keys,Coupled.mean_left (History.law laws) (fun k u => Mixed.rotated t z w i j d (k,u))]
  refine le_trans ?_ L.mean
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases h : ActiveKey (secret k)
  · rw [History.law,Coupled.mean_left (dist laws) (fun R p => Mixed.rotated t z w i j d (k,R,p))]
    refine (Finset.expect_le_expect fun R _ => Mixed.selected laws t z w i j d k R).trans ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun u _ => possible L k t i j laws h u
  simp only [Mixed.rotated,h,false_and,Set.ofPred_false,measureReal_empty]
  exact L.nonnegative k

theorem fixed_both :
    (μ).real (Set.ofPred (Renewal.missed t z w i j d)) ≤ 1/2^236 + c := by
  have h := (Rat.cast_le (K := ℝ)).mpr Mixed.charge.1
  push_cast at h
  have he := (add_le_add le_rfl (Mixed.layers laws t z w i j Mixed.ready).1).trans h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      ((add_le_add (Mixed.heavy laws) le_rfl).trans he)) (fixed_rotation L laws t z w i j)))
  intro a ha
  by_cases hg : Mixed.light a
  · rcases Mixed.separation t z w i j d a ha hg with e|e
    · exact Or.inl (Or.inr ⟨hg,e⟩)
    exact Or.inr e
  exact Or.inl (Or.inl (not_not.mp hg))

theorem fixed_pair :
    (μ).real (Set.ofPred (Paired.reject t i j d (z,w))) ≤
      (μ).real (Set.ofPred (Paired.silent t z w)) + (1/2^236 + c) :=
  (measureReal_mono (fun a h => Paired.classify t i j d (z,w) a h)
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (fixed_both L laws t z w i j)))
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
