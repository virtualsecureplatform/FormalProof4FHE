module
public import FormalProof4FHE.TFHE.PBSHarmonicInvert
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
open scoped Classical

variable {X : Type} [Fintype X] [AddCommGroup X]
variable (L : X → Tuple n) (v : Tuple n) (f : Tuple n → ℂ)
variable (hl : ∀ a b, L (a+b) = L a + L b)

/-- All exact linear relations, over the ring of 16-bit words. -/
def links := Finset.univ.filter fun k => ∀ a, dot k (L a) = 0

def residual := (links L).erase 0

omit [AddCommGroup X] in
theorem zero_link : 0 ∈ links L := by
  rw [links,Finset.mem_filter]
  simp [dot]

omit [AddCommGroup X] in
theorem mem (k : Tuple n) :
    k ∈ residual L ↔ k ≠ 0 ∧ ∀ a, dot k (L a) = 0 := by
  simp only [residual,links,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]

include hl in
theorem evaluate (k : Tuple n) :
    (𝔼 a, chi (dot k (v + L a)) * transform f k) =
      (flag (∀ a, dot k (L a) = 0) : ℂ) * (chi (dot k v) * transform f k) := by
  have he : ∀ a b, dot k (L (a+b)) = dot k (L a) + dot k (L b) :=
    fun a b => by rw [hl,right]
  simp only [right,add,mul_assoc]
  rw [←Finset.mul_expect,←Finset.expect_mul,cancel _ he,mul_left_comm]

include hl in
theorem sample :
    (𝔼 a, f (v + L a)) = ∑ k ∈ links L, chi (dot k v) * transform f k := by
  have hh : (𝔼 a, f (v + L a)) =
      𝔼 a, ∑ k, chi (dot k (v + L a)) * transform f k :=
    Finset.expect_congr rfl fun _ _ => (invert _ _).symm
  rw [hh,Finset.expect_sum_comm,links,Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evaluate L v f hl]
  split
  next h => rw [flag_true h,Complex.ofReal_one,one_mul]
  next h => rw [flag_false h,Complex.ofReal_zero,zero_mul]

include hl in
theorem gap :
    (𝔼 a, f (v + L a)) - (𝔼 x, f x) =
    ∑ k ∈ residual L, chi (dot k v) * transform f k := by
  rw [sample L v f hl,←Finset.sum_erase_add _ _ (zero_link L),at_zero]
  simp [residual,dot,zero]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
