module
public import FormalProof4FHE.TFHE.PBSOrderBandCertificate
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
variable (cs : Fin n → Cipher) (q : Tuple n)

/-- Rational comparison for r represented orders on a d-bit grid. -/
def chargeBound (g d m : ℕ) : ℚ :=
  (2^(d*m) * (2^63 * (49/32)^g))^2 * ((3/50) * 2^d)^g * 2^56

def fitsCount (g d m r : ℕ) : Bool := decide (chargeBound g d m ≤ 2^(4689*r))

theorem cast : (chargeBound n d (Greedy.gaps cs) : ℝ) =
    TwoWeights.limit tuned cs d ^ 2 * factor n d * 2^56 := by
  unfold chargeBound TwoWeights.limit factor
  push_cast
  rw [show 1+tuned.val = (49/32:ℝ) by change 1+(17:ℝ)/32=49/32;norm_num]

theorem test (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ LevelSix.finer cs) (hg : Quarter.grid d q)
    (I : Finset ℕ) (hn : I.Nonempty) (hf : OrderMix.full (List.ofFn q).tail I) :
    ¬ fitsCount n d (Greedy.gaps cs) I.card := by
  intro he
  have hx := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true he)
  rw [cast,Rat.cast_pow,Rat.cast_ofNat] at hx
  have hh := (TwoWeights.inside tuned cs q (Finset.mem_filter.mp hr).1).2 d hi hg
  have hu := (LevelSix.strictly_finer q cs hr).2
  refine (required cs q h hd hi hu hg I hn hf).not_ge (le_trans ?_ hx)
  have hv := TwoWeights.scale_pos tuned q
  unfold factor
  gcongr

theorem increase {g m : ℕ} (hd : 7 ≤ d) (hn : n ≤ g) (hm : m ≤ g-5268) :
    chargeBound n d m ≤ chargeBound g d (g-5268) := by
  have he : (1:ℚ) ≤ 3/50*2^d :=
    le_trans (by norm_num : (1:ℚ) ≤ 3/50*2^7)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) (by norm_num))
  unfold chargeBound
  gcongr <;> norm_num
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
