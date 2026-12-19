module
public import FormalProof4FHE.TFHE.PBSClippedFive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant
abbrev Bins := Transport.Angles
open Merge (representative)
open scoped Classical

abbrev Bin := Fin 2049

theorem digit (u : Bins) (i : RoundIdx) :
    Edge.θ (representative u) i = (u i).val := by
  have he := congrArg Fin.val (congrFun (Merge.bins u) i)
  norm_num [Transport.angles] at he
  norm_num [Edge.θ,nearest,halfStep]
  omega

def agrees (m : ℤ) (x : Bin) := ((x.val:ℤ)-m)%2048 = 0

theorem two (m : ℤ) :
    (𝔼 x, flag (agrees m x)) ≤ 2/2049 := by
  let P := fun x : Bin => agrees m x ∧ x.val < 2048
  let Q := fun x : Bin => x.val = 2048
  have hp := Five.unique_bound P (by
    intro x y hx hy
    apply Fin.ext
    unfold P agrees at hx hy
    omega)
  have hq := Five.unique_bound Q (fun x y hx hy => Fin.ext (hx.trans hy.symm))
  refine le_trans ?_ ((add_le_add hp hq).trans (by norm_num [Bin]))
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ => flag_union fun hx => ?_
  exact or_iff_not_imp_right.mpr fun h => ⟨hx,by unfold Q at h;omega⟩

def weight (x : Bin) : ℝ :=
  (1 + flag (x.val = 0) + flag (x.val = 2048)) / 2049

theorem positive (x : Bin) : 0 ≤ weight x := by
  unfold weight
  have h := flag_nonneg (x.val = 0)
  have h' := flag_nonneg (x.val = 2048)
  positivity

theorem per_bin (m : ℤ) (v : Bin) (h : m%2048 = 0 → v.val = 0 ∨ v.val = 2048) :
    (𝔼 x, flag (agrees m x)) ≤ weight v := by
  by_cases hu : v.val = 0 ∨ v.val = 2048
  · rcases hu with hv|hv <;> refine (two m).trans ?_ <;>
      simp [weight,hv] <;> norm_num
  have hz := mt h hu
  obtain ⟨hp,hq⟩ := not_or.mp hu
  rw [weight,flag_false hp,flag_false hq,add_zero,add_zero]
  rw [show (2049:ℝ) = Fintype.card Bin by norm_num [Bin]]
  apply Five.unique_bound
  intro x y hx hy
  apply Fin.ext
  unfold agrees at hx hy
  omega
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
