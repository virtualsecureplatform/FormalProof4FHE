module
public import FormalProof4FHE.TFHE.PBSFineGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

/-- Ordinary six-bit digit magnitude. Only the exceptional grid
offset uses the previously certified perturbation envelope. -/
def height (wide : Bool) (k : Bin) :=
  if wide then envelope k else ((k.val:ℤ)-32).natAbs

def tilt (wide : Bool) (k : Bin) := (height wide k:ℝ)^2/24576

def polynomial (wide : Bool) (k : Bin) : ℕ :=
  let u := (height wide k)^2
  9*24576^3 + 9*24576^2*u + 110592*u^2 + 2*u^3

theorem maximum (wide : Bool) (k : Bin) : height wide k ≤ 32 := by
  rw [height]
  split
  · exact min_le_left _ _
  omega

theorem poly_bound (wide : Bool) (k : Bin) :
    Real.exp (tilt wide k) ≤ polynomial wide k / (9*24576^3:ℝ) := by
  have hx : 0 ≤ tilt wide k := by unfold tilt; positivity
  have h : |tilt wide k| ≤ 1 := by
    rw [abs_of_nonneg hx,tilt]
    have he : (height wide k:ℝ) ≤ 32 := by exact_mod_cast maximum _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (height wide k)]
  have ht := (abs_le.mp (Real.exp_bound h (show (0:ℕ) < 3 by decide))).2
  rw [abs_of_nonneg hx] at ht
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  unfold polynomial
  dsimp only
  push_cast
  unfold tilt at *
  linarith

def cost (wide : Bool) : ℕ := if wide then 1015401 else 1014072

theorem level_mean (wide : Bool) :
    (𝔼 k, Real.exp (tilt wide k)) ≤ (cost wide:ℝ)/1000000 := by
  have h : (∑ k, polynomial wide k) * 1000000 ≤ cost wide * 64 * (9*24576^3) := by
    rw [← List.sum_ofFn]
    cases wide <;> decide +kernel
  refine (Finset.expect_le_expect fun k _ => poly_bound wide k).trans ?_
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,← Nat.cast_sum,Fintype.card_fin]
  have hc : ((∑ k, polynomial wide k : ℕ):ℝ) * 1000000 ≤
      cost wide * 64 * (9*24576^3:ℝ) := by exact_mod_cast h
  linarith

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
