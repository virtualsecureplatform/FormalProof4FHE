module
public import FormalProof4FHE.TFHE.PBSChordStock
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

/-- Several dependencies are allowed, and only a subset of their
positions needs to have a long chord. -/
def spread (k : Tuple n) (h : ℕ) :=
  ∃ J : Finset (Fin n), h ≤ J.card ∧ ∀ j ∈ J, 1 ≤ ‖chi (k j)-1‖

theorem far (k : Z) (h : 1 ≤ ‖chi k-1‖) : factor k ≤ 1/16 := by
  have hn : k ≠ 0 := by rintro rfl; norm_num [Harmonic.zero] at h
  rw [factor,ite_eq_right hn]
  exact (min_le_right _ _).trans (div_le_self (by norm_num) h)

theorem discount (k : Tuple n) {h : ℕ} (hk : spread k h) :
    product k ≤ 1/2^(4*h) := by
  obtain ⟨J,hj,hf⟩ := hk
  have he := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
    (fun j _ => nonneg (k j))
    (g := fun j => if j ∈ J then (1:ℝ)/16 else 1)
    (fun j _ => by split
                   next h => exact far _ (hf j h)
                   exact top _)
  rw [←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,
    div_pow,one_pow] at he
  refine he.trans ?_
  rw [pow_mul,show (2:ℝ)^4 = 16 by norm_num]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)

theorem dense {h b : ℕ} (hn : 0 < n)
    (hc : (Harmonic.residual (requests cs)).card ≤ 2^b)
    (hs : ∀ k ∈ Harmonic.residual (requests cs), spread k h)
    (he : n+52+b ≤ 4*h) : ready cs 41 := by
  unfold ready weight
  refine (Finset.sum_le_sum fun k hk => discount k (hs k hk)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hb : ((Harmonic.residual (requests cs)).card:ℝ) ≤ 2^b := by exact_mod_cast hc
  have hp := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(n+52+b))
    (pow_le_pow_right₀ (by norm_num) he)
  refine (mul_le_mul hb hp (by positivity) (by positivity)).trans ?_
  rw [pow_add (2:ℝ) (n+52) b,show 41+11 = 52 by rfl]
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  exact hh
end Circuit.Chord
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
