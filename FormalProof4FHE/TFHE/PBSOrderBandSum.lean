module
public import FormalProof4FHE.TFHE.PBSOrderBandBins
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

theorem small (hd : 7 ≤ d) (hi : d < 9) :
    ∑ b, fee (point d b) ≤ (3/50:ℝ)*2^d := by
  have hu : ∑ b, cost (point d b) ≤ (3/50:ℚ)*2^d := by
    interval_cases d
    · exact short 0
    exact short 1
  refine (Finset.sum_le_sum fun b _ => LevelSix.major (point d b)).trans ?_
  rw [← Rat.cast_sum]
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,cost] using (Rat.cast_le (K:=ℝ)).mpr hu

theorem total (hd : 7 ≤ d) (hi : d ≤ 16) :
    ∑ b, fee (point d b) ≤ (3/50:ℝ)*2^d := by
  rcases lt_or_ge d 9 with h|h
  · exact small hd h
  have hc : (∑ b : Bin, (cost (low b):ℝ)) ≤ (3/50:ℝ)*512 := by
    rw [←Rat.cast_sum]
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr coarse
  rw [← Equiv.sum_comp (split h) (fun i => fee (point d i)),Fintype.sum_prod_type]
  refine le_trans (b := ∑ b : Bin, ∑ _ : Fin (2^(d-9)), (cost (low b):ℝ))
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => mono _ _ (lower hi h b x)) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2^(d-9))).trans_eq ?_
  rw [mul_comm,mul_assoc,show (512:ℝ) = 2^9 by norm_num,←pow_add,Nat.add_sub_of_le h]

def spell (d : ℕ) (b : Fin n → Fin (2^d)) : Tuple n := point d ∘ b

theorem price (n : ℕ) (hd : 7 ≤ d) (hi : d ≤ 16) :
    ∑ b, (TwoWeights.scale tuned (spell (n:=n) d b))⁻¹^2 ≤ ((3/50:ℝ)*2^d)^n := by
  have hh := Fintype.prod_sum (fun (_ : Fin n) (i : Fin (2^d)) => fee (point d i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  simp only [LevelSix.factor,spell,Function.comp_apply,←hh]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
    pow_nonneg (inv_nonneg.mpr (TwoWeights.gain_pos tuned _).le) _) (total hd hi) n
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
