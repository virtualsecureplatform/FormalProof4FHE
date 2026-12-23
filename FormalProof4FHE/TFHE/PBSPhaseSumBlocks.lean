module
public import FormalProof4FHE.TFHE.PBSPhaseSumDual
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

variable {K e : ℝ}

variable [Nonempty X] (D : ℕ)
variable (hr : regular sample label e) (he : 0 ≤ e) (hd : fibres v r D)
variable (hl : r ≤ L.count (v ∘ label))

include hr he hd hl in
theorem two (M : List (Y → A)) (hm : r ≤ M.count (v ∘ label)) (s : S) (u : A) :
    weight sample state (L ++ M) s z u ≤ cost e (Fintype.card S) r D := by
  apply le_of_sq_le_sq _ (by unfold cost; positivity)
  rw [weight,append,sq (cost _ _ _ _)]
  exact smooth sample state label L _ v r z D hr he hd hl
    (fun b => dual_rev sample state label M v r D hr he hd hm b u) s

include hr he hd in
/-- The matching positions can be arbitrarily far apart. The process
continues to use the true state and the actual increment function on
every intervening step. -/
theorem bound (hh : 2*r ≤ L.count (v ∘ label)) (s : S) (u : A) :
    weight sample state L s z u ≤ cost e (Fintype.card S) r D := by
  have h := List.replicate_sublist_iff.mpr hh
  rw [two_mul,List.replicate_add] at h
  obtain ⟨L,M,rfl,hL,hM⟩ := List.append_sublist_iff.mp h
  exact two sample state label L v r z D hr he hd
    (List.replicate_sublist_iff.mp hL) M (List.replicate_sublist_iff.mp hM) s u
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
