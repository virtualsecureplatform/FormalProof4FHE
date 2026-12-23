module
public import FormalProof4FHE.TFHE.PBSShuffleSumState
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {X S Y : Type} [Fintype X] [Fintype S] (sample : S → X → Y) (state : Y → S)
open PhaseSum (walk weight regular)
variable (label : Y → B) {e : ℝ} (hr : regular sample label e) (he : 0 ≤ e)
variable {Q : Type} (v : Q → B → A)
variable [Nonempty X]

include hr he in
theorem select {U L : List Q} (h : U.Sublist L) (D : ℝ) (hd : 0 ≤ D)
    (f : A → ℝ) (hf : forces (U.map v) f D) (s : S) (z : A) :
    walk sample state (increments label v L) (fun _ => f) s z ≤
      √(e * Fintype.card S) ^ U.length * D := by
  induction h generalizing s z f with
  | slnil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact (show ∀ a, f a ≤ D from hf) z
  | cons a _ ih =>
    exact Finset.expect_le Finset.univ_nonempty fun _ _ => ih f hf _ _
  | cons_cons a _ ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact collect sample state label hr he (v a) _ f _ (by positivity) s z
      (fun p hp b => ih _ (hf p hp) b z)

include hr he in
theorem shuffled {U L : List Q} (h : U.Subperm L) (D : ℝ) (hd : 0 ≤ D)
    (f : A → ℝ) (hf : forces (U.map v) f D) (s : S) (z : A) :
    walk sample state (increments label v L) (fun _ => f) s z ≤
      √(e * Fintype.card S) ^ U.length * D := by
  obtain ⟨W,hw,hl⟩ := h
  rw [← hw.length_eq]
  exact select sample state label hr he v hl D hd f (perm (hw.symm.map v) f D hf) s z
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
