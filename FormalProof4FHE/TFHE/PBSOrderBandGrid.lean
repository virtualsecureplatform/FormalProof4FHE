module
public import FormalProof4FHE.TFHE.PBSOrderMixPoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderBand
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)
open LevelSix (fee rational)
variable {n d : ℕ}
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000

def point (d : ℕ) (a : Fin (2^d)) : Z := ⟨(a.val*2^(16-d))%65536,by omega⟩

theorem integer (hd : d ≤ 16) (a : Fin (2^d)) :
    (point d a).val = a.val * 2^(16-d) := by
  apply Nat.mod_eq_of_lt
  refine (Nat.mul_lt_mul_of_pos_right a.isLt (by positivity : 0 < 2^(16-d))).trans_eq ?_
  rw [←pow_add,Nat.add_sub_of_le hd]
  rfl

theorem recover (a : Z) (h : 2^(16-d) ∣ a.val) :
    point d (Quarter.index d a) = a := by
  apply Fin.ext
  exact (congrArg (· % 65536) (Nat.div_mul_cancel h)).trans (Nat.mod_eq_of_lt a.isLt)

theorem mono (a b : Z) (h : Arc.radius b ≤ Arc.radius a) :
    fee a ≤ ((rational b)⁻¹^2:ℚ) := by
  have he : (1:ℝ) ≤ (rational b : ℝ) := by exact_mod_cast (le_max_left (1:ℚ) _)
  have hu : (rational b:ℝ) ≤ TwoWeights.gain tuned a := by
    rw [rational,Rat.cast_max,Rat.cast_one]
    refine max_le (TwoWeights.lower tuned _) (le_trans ?_ (le_max_right _ _))
    have hs : Real.sin (Real.pi * Arc.radius b / 65536) ≤
        Real.sin (Real.pi * Arc.radius a / 65536) := by
      have ha : (Arc.radius a:ℝ) ≤ 32768 := by
        exact_mod_cast (show Arc.radius a ≤ 32768 by unfold Arc.radius;omega)
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · exact le_trans (by linarith only [Real.pi_pos]) (by positivity : (0:ℝ) ≤ _)
      · linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]
      gcongr
    change _ ≤ 1 - (17:ℝ)/32 + 16*(17/32:ℝ)*‖chi a-1‖
    push_cast
    linarith only [Arc.chord a,hs,Arc.sine b]
  push_cast
  unfold fee
  exact pow_le_pow_left₀ (inv_nonneg.mpr (TwoWeights.gain_pos tuned a).le)
    ((inv_le_inv₀ (TwoWeights.gain_pos tuned a) (lt_of_lt_of_le zero_lt_one he)).mpr hu) 2
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
