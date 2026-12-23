module
public import FormalProof4FHE.TFHE.PBSHarmonicBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable (f : Z → Y) (k v : Z)

def rate (k : Z) :=
  if k = 0 then (1:ℝ) else min 1 ((1/8)/‖chi k-1‖)

theorem nonneg : 0 ≤ rate k := by unfold rate; split <;> positivity

theorem rate_le : rate k ≤ 1 := by unfold rate; split <;> simp

def account := ∑ y, ‖piece (fun a => f a = y) k v‖

omit [DecidableEq Y] in
theorem unit_cost : account f k v ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ => mass (fun a => f a = y) k v).trans ?_
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [Finset.sum_eq_single (f x),flag_true rfl]
  · exact fun y _ h => flag_false (Ne.symm h)
  simp

theorem split_cost (hs : ∀ y, segment fun a => f a = y)
    (hc : (Finset.univ.image f).card ≤ 4096) :
    ‖chi k-1‖ * account f k v ≤ 1/8 := by
  rw [account,Finset.mul_sum]
  let A := Finset.univ.image f
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · have he := Finset.sum_le_sum fun y (_ : y ∈ A) =>
      endpoint (fun a => f a = y) k v (hs y)
    rw [Finset.sum_const,nsmul_eq_mul] at he
    refine he.trans ?_
    have hm : (A.card:ℝ) ≤ 4096 := by exact_mod_cast hc
    linarith only [hm]
  intro y _ hy
  have hn (a) : f a ≠ y := fun e => hy (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,e⟩)
  simp [piece,hn]

theorem total (hs : ∀ y, segment fun a => f a = y)
    (hc : (Finset.univ.image f).card ≤ 4096) : account f k v ≤ rate k := by
  unfold rate
  split
  · exact unit_cost f k v
  next hk =>
    refine le_min (unit_cost f k v) ?_
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (mt (primitive k).mp hk))
    rw [le_div_iff₀ hp,mul_comm]
    exact split_cost f k v hs hc
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
