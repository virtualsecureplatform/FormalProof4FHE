module
public import FormalProof4FHE.TFHE.PBSLevelSixFee
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000

def tuple (b : Fin n → C) : Tuple n := fun i => point (b i)

def choices (n : ℕ) := Finset.univ.filter fun b : Fin n → C =>
  TwoWeights.scale tuned (tuple b) < 2^4950

def menu (n : ℕ) := ((choices n).image tuple).filter useful

theorem reconstruct (a : Z) (h : 2^(16-6) ∣ a.val) : point (Quarter.index 6 a) = a := by
  apply Fin.ext
  exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h)

theorem listed (q : Tuple n) (hr : useful q) (hg : Quarter.grid 6 q)
    (hs : TwoWeights.scale tuned q < 2^4950) : q ∈ menu n := by
  let b := fun i => Quarter.index 6 (q i)
  have he : tuple b = q := funext fun i => reconstruct _ (hg i)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [he]⟩,he⟩,hr⟩

theorem factor (q : Tuple n) : (TwoWeights.scale tuned q)⁻¹^2 = ∏ i, fee (q i) := by
  rw [TwoWeights.scale,←Finset.prod_inv_distrib,←Finset.prod_pow]
  rfl

theorem total_fee (n : ℕ) :
    (∑ b : Fin n → C, (TwoWeights.scale tuned (tuple b))⁻¹ ^ 2) ≤ (3541/1000:ℝ)^n := by
  have hh := Fintype.prod_sum (fun (_ : Fin n) (i : C) => fee (point i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  simp only [factor,tuple,←hh]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
    pow_nonneg (inv_nonneg.mpr (TwoWeights.gain_pos tuned _).le) _) total n
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
