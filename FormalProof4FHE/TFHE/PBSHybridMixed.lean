module
public import FormalProof4FHE.TFHE.PBSHybridDetect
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
variable (z y : Frame)

set_option exponentiation.threshold 8192
local notation "v" => logic (source bits) os

theorem bad {u : ℕ} {c : ℝ} (L : Margin.Limit d c) (h : Room d u) (ho : ¬computed os o)
    (m : Inputs (n+1)) :
    (μ).real (Set.ofPred (danger t d bits os o z y m)) ≤
      1/2^896 + (Address.bill u + c) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (Mixed.heavy rows)
      ((measureReal_union_le _ _).trans (add_le_add (address t bits rows os o z y m u)
        (rotation t d bits rows os o z y m (v o.1) (v o.2) L)))))
  exact fun a he => or_iff_not_imp_left.mpr (detect t d bits os o z y m h ho a he)

theorem mixed {u w : ℕ} {c : ℝ} (L : Margin.Limit d c) (h : Room d u) (ho : ¬computed os o)
    (hw : Address.check u w) :
    price t d bits rows os o z y ≤ 1/2^5516 + (1/2^896 + (1/2^w + c)) := by
  have hc := (Finset.expect_nonneg (s := Finset.univ) fun a _ => L.nonnegative a).trans L.mean
  have hr : MeasurePreserving Prod.swap ((μ).prod ν) ((ν).prod μ) := Measure.measurePreserving_swap
  have he := hr.hasLaw.measureReal_eq
    (p := fun a => danger t d bits os o z y a.1 a.2) ((Set.to_countable _).measurableSet)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (inactive t bits rows os o z y ho) (he.le.trans ?_)))
  · intro a ha
    exact or_iff_not_imp_left.mpr fun hh => ⟨ha,not_not.mp hh⟩
  apply Gates.average _ _ (by positivity)
  exact fun m => (bad t d bits rows os o z y L h ho m).trans
    (add_le_add le_rfl (add_le_add (Address.checked hw) le_rfl))

theorem mixed_average {u w : ℕ} {c : ℝ} (L : Margin.Limit d c) (h : Room d u)
    (ho : ¬computed os o) (hw : Address.check u w) :
    average t d bits rows os o ≤ 1/2^5516 + (1/2^896 + (1/2^w + c)) :=
  Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => mixed t d bits rows os o _ _ L h ho hw
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
