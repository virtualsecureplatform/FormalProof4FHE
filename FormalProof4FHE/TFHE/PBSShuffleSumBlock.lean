module
public import FormalProof4FHE.TFHE.PBSShuffleSumMix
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

def disp (t : Fin r → B) := ∑ j, V j (t j)

def prepend (p : B → ℝ) (q : (Fin r → B) → ℝ) (t : Fin (r+1) → B) :=
  p (t 0) * q (Fin.tail t)

theorem norm_prepend (p : B → ℝ) (q : (Fin r → B) → ℝ)
    (hp : unitMass p) (hq : unitMass q) : unitMass (prepend p q) := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => B)
  rw [unitMass,← Fintype.sum_equiv e (fun t => (prepend p q (e t))^2) _
    (fun _ => rfl),Fintype.sum_prod_type]
  have he (b : B) (t : Fin r → B) : e (b,t) = Fin.cons b t := rfl
  simp only [he,prepend,Fin.cons_zero,Fin.tail_cons,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    ((one_mul _).le.trans hq)

theorem collapse (v : B → A) (p : B → ℝ) (q : (Fin r → B) → ℝ) :
    mix (disp V) q (mix v p f) = mix (disp (Fin.cons v V)) (prepend p q) f := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => B)
  ext z
  rw [mix,mix,← Fintype.sum_equiv e
    (fun t => prepend p q (e t) * f (z + disp (Fin.cons v V) (e t))) _
    (fun _ => rfl),Fintype.sum_prod_type,Finset.sum_comm]
  simp only [mix,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  have he : e (b,t) = Fin.cons b t := rfl
  rw [he,prepend,Fin.tail_cons,Fin.cons_zero,disp,disp,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,add_left_comm,add_comm,mul_assoc,mul_left_comm]
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
