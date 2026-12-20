module
public import FormalProof4FHE.TFHE.PBSChordInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chord
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
open Harmonic (Tuple)
variable (cs : Log n Cipher) (u : Fin n → Vector) (y : Log n ColumnLaw.Cell)

def product (k : Tuple n) := ∏ j, factor (k j)

def weight := ∑ k ∈ Harmonic.residual (requests cs), product k

theorem mode_le (k : Tuple n) :
    ‖mode (target s x i cs u y) k (Harmonic.shift s x i cs)‖ ≤ (1/2048)^n * product k := by
  rw [mode,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => piece_le s x i (cs j,u j) (y j) (k j) (Harmonic.shift s x i cs j))).trans_eq ?_
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,product]

theorem contrast_le :
    |Offset.contrast s x i cs u y| ≤ (1/2048)^n * weight cs := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,Harmonic.contrast,weight,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => mode_le s x i cs u y k)

theorem covered {δ : ℝ} (h : (1/2048)^n * weight cs ≤ δ) :
    ColumnLaw.covered s x cs y δ := by
  intro l v
  have hh := (abs_le.mp ((contrast_le s x l cs v y).trans h)).1
  unfold Offset.contrast at hh
  linarith only [hh]

/-- A numerical test involving only the signed requests. It can be
evaluated separately for each chronological record. -/
def ready (p : ℕ) := weight cs ≤ n / 2^(n+(p+11))

theorem range (p : ℕ) (h : ready cs p) :
    ColumnLaw.covered s x cs y (Logged.tolerance n p) := by
  refine covered s x cs y ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  rw [Logged.tolerance,pow_add,show (4096:ℝ) = 2048*2 by norm_num,mul_pow,div_pow,one_pow]
  field_simp
end Circuit.Chord
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
