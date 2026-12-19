module
public import FormalProof4FHE.TFHE.PBSPivotScore
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Slide
open Branch (start ordered_start)
variable {n c f : ℕ}

theorem reach_start (os : List Op) (o : Op) (h : start n (o::os)) :
    reach n (os.length+1) os o := by
  induction os generalizing o with
  | nil =>
    have hh : firstRead n [] o := ⟨Fin.ofNat (n+1) o.1,trivial,.inl rfl⟩
    simp [reach,hh]
  | cons p os ih =>
    rw [reach]
    by_cases hr : firstRead n (p::os) o
    · rw [ite_eq_left hr]
    rw [ite_eq_right hr]
    apply Bool.or_eq_true_iff.mpr
    rcases h.2.resolve_left hr with h₀|h₀
    · left
      simp only [h₀,Slide.ready,↓reduceIte]
      exact ih p h.1
    right
    simp only [h₀,Slide.ready,↓reduceIte]
    exact ih p h.1

theorem wire_start (os : List Op) (i : ℕ) (h : start n os) : wire n os i := by
  induction os generalizing i with
  | nil => exact rfl
  | cons p os ih =>
    cases i with
    | zero => exact reach_start _ _ h
    | succ i => exact ih i h.1

theorem fits_start (os : List Op) (o : Op) (h : start n (o::os)) (hn : os.length ≤ 4210) :
    fits n os (ordered o) :=
  ⟨hn,reach_start _ _ (ordered_start _ _ h),wire_start _ _ h.1,wire_start _ _ h.1⟩

theorem starts (os : List Op) (h : start n os) (hn : os.length ≤ 4211) :
    Route.accepts (score n c f) (198+c) os := by
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    rw [List.length_cons] at hn
    exact ⟨ih h.1 (by omega),covered os o (fits_start os o h (by omega))⟩

def cones (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => cones n os ∧ start n (Cone.schedule n os o) ∧ (Cone.schedule n os o).length ≤ 4211

theorem from_cones (os : List Op) (h : cones n os) : Route.accepts (score n c f) (198+c) os := by
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih h.1,sliced _ _ (fits_start _ _ h.2.1 ?_)⟩
    exact Nat.le_of_succ_le_succ h.2.2
end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
