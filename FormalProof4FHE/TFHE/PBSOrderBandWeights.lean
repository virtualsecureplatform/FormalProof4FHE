module
public import FormalProof4FHE.TFHE.PBSOrderBandUnion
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

def factor (n d : ℕ) : ℝ := ((3/50:ℝ)*2^d)^n

def share (d : ℕ) (q : Tuple n) :=
  (TwoWeights.scale tuned q)⁻¹^2 / (factor n d * 2^56)

theorem positive (d : ℕ) (q : Tuple n) : 0 ≤ share d q := by
  have hh := TwoWeights.scale_pos tuned q
  unfold share factor
  positivity

theorem sum_share (n : ℕ) (hd : 7 ≤ d) (hi : d ≤ 16) :
    (∑ b, share d (spell (n:=n) d b)) ≤ 1/2^56 := by
  rw [show (fun b => share d (spell (n:=n) d b)) =
      fun b => (TwoWeights.scale tuned (spell d b))⁻¹^2 / (factor n d * 2^56) from rfl,
    ←Finset.sum_div]
  refine (div_le_div_of_nonneg_right (price n hd hi)
    (by unfold factor;positivity : 0 ≤ factor n d * 2^56)).trans_eq ?_
  unfold factor
  field_simp

theorem enough (d : ℕ) (q : Tuple n) (r : ℕ)
    (h : (TwoWeights.scale tuned q)^2 * factor n d * 2^56 ≤ 2^(4689*r)) :
    1/2^(4689*r) ≤ share d q := by
  have hh := TwoWeights.scale_pos tuned q
  rw [share,inv_pow,←one_div,div_div,←mul_assoc]
  exact one_div_le_one_div_of_le (by unfold factor;positivity) h

def bought (cs : Fin n → Cipher) (d : ℕ) :=
  hit cs (spell d) (fun b => share d (spell d b))

def found (cs : Fin n → Cipher) :=
  ∃ i : Fin 10, bought cs (7+i.val)
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
