module
public import FormalProof4FHE.TFHE.PBSMixedCountPerm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

variable (L R : List C) (z : Pos)

theorem split :
    paths (L++R) z = ∑ w, paths L w * paths R (z-w) := by
  induction R generalizing z with
  | nil =>
    rw [List.append_nil,Finset.sum_eq_single z]
    · simp [paths]
    · intro w _ hw
      simp [paths,sub_ne_zero.mpr (Ne.symm hw)]
    simp
  | cons a R ih =>
    rw [sum_left]
    simp only [ih,paths,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by rw [sub_right_comm]

def collision (L : List C) := paths (L++opposite L) 0

theorem squares : collision L = ∑ w, paths L w ^ 2 := by
  simp only [collision,split,zero_sub,reverse_sign,sq]

theorem translate : (∑ w, paths R (z-w)^2) = collision R := by
  rw [squares]
  exact Equiv.sum_comp (Equiv.subLeft z) (fun w => paths R w ^ 2)

theorem join {M : ℕ} (hl : collision L ≤ M) (hr : collision R ≤ M) :
    paths (L++R) z ≤ M := by
  rw [split]
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (paths L) (fun w => paths R (z-w))
  rw [←squares,translate] at he
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    (he.trans ((Nat.mul_le_mul hl hr).trans_eq (sq M).symm))
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
