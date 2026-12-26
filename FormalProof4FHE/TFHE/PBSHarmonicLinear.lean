module
public import FormalProof4FHE.TFHE.PBSHarmonicRoot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
abbrev Tuple (n : ℕ) := Fin n → Z
open scoped Classical

def dot (a b : Tuple n) : Z := ∑ i, a i * b i

theorem left (a b c : Tuple n) : dot (a+b) c = dot a c + dot b c := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem right (a b c : Tuple n) : dot a (b+c) = dot a b + dot a c := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem diff (a b c : Tuple n) : dot a (b-c) = dot a b - dot a c := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem swap (a b : Tuple n) : dot a b = dot b a := by
  simp only [dot,mul_comm]

theorem separates (a : Tuple n) : (∀ b, dot b a = 0) ↔ a = 0 := by
  refine ⟨fun h => funext fun i => ?_,?_⟩
  · simpa [dot] using h (fun j => if i = j then 1 else 0)
  rintro rfl b
  simp [dot]

/-- This applies both to the full word vector and to a possibly
singular family of signed linear forms on a shared column. -/
theorem cancel {X : Type} [Fintype X] [AddCommGroup X]
    (f : X → Z) (h : ∀ a b, f (a+b) = f a + f b) :
    (𝔼 x, chi (f x)) = (flag (∀ x, f x = 0) : ℂ) := by
  by_cases hg : ∀ x, f x = 0
  · rw [flag_true hg]
    simp only [hg,zero,Fintype.expect_const,Complex.ofReal_one]
  rw [flag_false hg,Complex.ofReal_zero]
  obtain ⟨a,ha⟩ := not_forall.mp hg
  let u := 𝔼 x, chi (f x)
  have he : chi (f a) * u = u := by
    unfold u
    rw [Finset.mul_expect]
    exact Fintype.expect_equiv (Equiv.addLeft a) _ _ fun x => ((congrArg chi
      (h a x)).trans (add _ _)).symm
  have hn : chi (f a) - 1 ≠ 0 := sub_ne_zero.mpr (mt (primitive _).mp ha)
  exact (mul_eq_zero.mp (show (chi (f a)-1)*u = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left hn
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
