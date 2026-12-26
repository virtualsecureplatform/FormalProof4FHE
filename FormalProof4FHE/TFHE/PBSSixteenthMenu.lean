module
public import FormalProof4FHE.TFHE.PBSSixteenthTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sixteenth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000
open Eighth (pair fee fee_bound)

def tuple (b : Fin n → Fin 16) : Tuple n := fun i => word (b i)

def choices (n : ℕ) := Finset.univ.filter fun b : Fin n → Fin 16 =>
  scale (tuple b) < 2^1995

def menu (n : ℕ) := ((choices n).image tuple).filter OctSum.repeated

theorem reconstruct (a : Z) (h : 2^(16-4) ∣ a.val) : word (Quarter.index 4 a) = a := by
  apply Fin.ext
  exact Nat.div_mul_cancel h

theorem listed (q : Tuple n) (hr : OctSum.repeated q) (hg : Quarter.grid 4 q)
    (hs : scale q < 2^1995) : q ∈ menu n := by
  let b := fun i => Quarter.index 4 (q i)
  have he : tuple b = q := funext fun i => reconstruct _ (hg i)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [he]⟩,he⟩,hr⟩

theorem factor (q : Tuple n) : (scale q)⁻¹^3 = ∏ i, fee (q i) := by
  rw [Quarter.scale,←Finset.prod_inv_distrib,←Finset.prod_pow]
  rfl

theorem total_fee (n : ℕ) :
    (∑ b : Fin n → Fin 16, (scale (tuple b))⁻¹ ^ 3) ≤ (15/8:ℝ)^n := by
  have hh := Fintype.prod_sum (fun (_ : Fin n) (i : Fin 16) => fee (word i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  simp only [factor,tuple,←hh]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
    pow_nonneg (inv_nonneg.mpr (Quarter.gain_pos _).le) _) total n
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
