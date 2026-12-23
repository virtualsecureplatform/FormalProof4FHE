import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationLayout

/-! # A uniform secret supplies an unequal pair in every group except with negligible probability -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

theorem missing_card (i : Fin d) :
    (Finset.univ.filter fun z : Z ↦ ¬available k z i).card * 2^(w) ≤ Fintype.card (Z) := by
  let S := Finset.univ.filter fun z : Z ↦ ¬available k z i
  let fill : S × Bits (w) → Z := fun x l ↦
    let p : Fin d × Fin (w) := finProdFinEquiv.symm l
    if p.1 = i then x.2 p.2 else x.1.val l
  have hi : Function.Injective fill := by
    rintro ⟨⟨z,hz⟩,b⟩ ⟨⟨u,hu⟩,c⟩ he
    apply Prod.ext
    · apply Subtype.ext
      funext l
      obtain ⟨⟨j,t⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := w)).surjective l
      by_cases hj : j = i
      · subst j
        have hp := (Finset.mem_filter.mp hz).2
        have hq := (Finset.mem_filter.mp hu).2
        exact (Bool.eq_false_iff.mpr (fun ht ↦ hp ⟨t,ht⟩)).trans
          (Bool.eq_false_iff.mpr (fun ht ↦ hq ⟨t,ht⟩)).symm
      simpa only [fill,slot,Equiv.symm_apply_apply,ite_eq_right hj] using congrFun he (slot k j t)
    funext t
    simpa only [fill,slot,Equiv.symm_apply_apply,ite_true] using congrFun he (slot k i t)
  simpa only [Fintype.card_prod,Fintype.card_coe,Bits,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,S] using Fintype.card_le_of_injective fill hi

noncomputable def failure := 𝔼 z : Z, if ¬ready k z then (1:ℝ) else 0

theorem failure_bound : failure k ≤ d * (1/2:ℝ)^(w) := by
  let f (i : Fin d) (z : Z) := if ¬available k z i then (1:ℝ) else 0
  refine le_trans (b := 𝔼 z : Z, ∑ i : Fin d, f i z) ?_ ?_
  · apply Finset.expect_le_expect
    intro z _
    have hh (i) : 0 ≤ f i z := by unfold f; split <;> norm_num
    split
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      simpa only [f,ite_eq_left hi] using Finset.single_le_sum (fun i _ ↦ hh i) (Finset.mem_univ i)
    exact Finset.sum_nonneg fun i _ ↦ hh i
  rw [Finset.expect_sum_comm]
  have ht (i : Fin d) : (𝔼 z : Z, f i z) ≤ (1/2:ℝ)^(w) := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast missing_card k i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ht i)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem failure_small : negligible (fun j ↦ ENNReal.ofReal (failure j)) := by
  refine negligible_of_le ?_ (scaled ((Polynomial.X+1)^2) DiscreteGaussianTail.half_pow_negligible)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (failure_bound j).trans ?_
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold scale
  exact (Nat.le_succ j).trans (Nat.le_self_pow (by decide) _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
