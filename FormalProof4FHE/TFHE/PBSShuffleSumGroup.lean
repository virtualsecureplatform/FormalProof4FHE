module
public import FormalProof4FHE.TFHE.PBSShuffleSumBlock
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
variable {r : ℕ} (V : Fin r → B → A) (f : A → ℝ) (D : ℝ)

theorem group (T : List (B → A))
    (h : ∀ p, unitMass p → forces T (mix (disp V) p f) D) :
    forces (List.ofFn V ++ T) f D := by
  induction r generalizing f with
  | zero =>
    rw [List.ofFn_zero,List.nil_append]
    have hs := h (fun _ => 1) (by simp [unitMass])
    rwa [show mix (disp V) (fun _ => 1) f = f by ext z; simp [mix,disp]] at hs
  | succ r ih =>
    rw [List.ofFn_succ,List.cons_append,forces]
    intro p hp
    apply ih
    intro q hq
    rw [collapse,show Fin.cons (V 0) (fun i => V i.succ) = V from Fin.cons_self_tail V]
    exact h _ (norm_prepend p q hp hq)

def fibres (M : ℕ) :=
  ∀ u, (Finset.univ.filter fun t => disp V t = u).card ≤ M

theorem cap {M : ℕ} (hm : fibres V M) (z u : A) :
    ∑ t, flag (z + disp V t = u) ≤ (M:ℝ) := by
  simp only [flag,←Finset.sum_filter]
  simpa [eq_sub_iff_add_eq'] using hm (u-z)
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
