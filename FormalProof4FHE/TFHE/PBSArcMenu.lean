module
public import FormalProof4FHE.TFHE.PBSArcFee
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (gain scale)
open Rotor (C point)
variable {n : ℕ}
set_option exponentiation.threshold 26000

def tuple (b : Fin n → C) : Tuple n := fun i => point (b i)

def choices (n : ℕ) := Finset.univ.filter fun b : Fin n → C =>
  scale (tuple b) < 2^2244

def menu (n : ℕ) := ((choices n).image tuple).filter Rotor.rich

theorem reconstruct (a : Z) (h : 2^(16-5) ∣ a.val) : point (Quarter.index 5 a) = a := by
  apply Fin.ext
  exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h)

theorem listed (q : Tuple n) (hr : Rotor.rich q) (hg : Quarter.grid 5 q)
    (hs : scale q < 2^2244) : q ∈ menu n := by
  let b := fun i => Quarter.index 5 (q i)
  have he : tuple b = q := funext fun i => reconstruct _ (hg i)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [he]⟩,he⟩,hr⟩

theorem factor (q : Tuple n) : (scale q)⁻¹^4 = ∏ i, fee (q i) := by
  rw [Quarter.scale,←Finset.prod_inv_distrib,←Finset.prod_pow]
  rfl

theorem total_fee (n : ℕ) :
    (∑ b : Fin n → C, (scale (tuple b))⁻¹ ^ 4) ≤ (75/32:ℝ)^n := by
  have hh := Fintype.prod_sum (fun (_ : Fin n) (i : C) => fee (point i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  simp only [factor,tuple,←hh]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
    pow_nonneg (inv_nonneg.mpr (Quarter.gain_pos _).le) _) total n
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
