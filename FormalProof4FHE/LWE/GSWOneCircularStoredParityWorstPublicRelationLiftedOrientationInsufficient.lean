import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationExact

/-! # The slice and permutation estimates alone cannot imply circular security -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
open Tangent.Clique.Direct.Reorder (template orbit_bound)
namespace Limit
variable {n m : ℕ}
local notation "V" => Bits n
local notation "G" => Equiv.Perm (Fin n)

open Filter
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

abbrev Table := ∀ j : ℕ, Secret j → Secret j → ℝ

def Estimates (F : Table) : Prop :=
  (∀ j s t, 0 ≤ F j s t ∧ F j s t ≤ 1 ∧ F j s (blank j) = 0) ∧
  negligible (fun j ↦ ENNReal.ofReal (massAbs (signedMean (F j)))) ∧
  ∀ Q : Polynomial ℕ, ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
    ∀ j, (∀ m, 2^(depth j - m) ≤ Q.eval j → Mixed m [] (signedMean (F j)) (δ j)) ∧
      (∀ (f : Bits (depth j) → Secret j), Function.Injective f →
        ∀ (book : Fin (Q.eval j) → Secret j) (pick : Bits (depth j) → Fin (Q.eval j)),
          (𝔼 a, |F j (f a) (book (pick a))|) ≤ δ j)

theorem lower (j : ℕ) : j ≤ depth j ∧ depth j ≤ dimension j := by
  constructor
  · unfold depth scale
    exact (Nat.le_succ j).trans (Nat.le_self_pow (by decide) _)
  have := halves j
  have := space j
  omega

theorem mass_small :
    negligible (fun j ↦ ENNReal.ofReal (massAbs (signedMean (test (n := dimension j))))) := by
  refine negligible_of_le ?_ (scaled (size+1) DiscreteGaussianTail.half_pow_negligible)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  refine (mean _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((lower j).1.trans (lower j).2)

theorem shortfall (j m q : ℕ) (hq : 2^(depth j-m) ≤ q) :
    (1/2:ℝ)^m ≤ (q:ℝ) * (1/2:ℝ)^j := by
  have hd := (lower j).1
  calc
    _ = (2:ℝ)^(depth j-m) * (1/2:ℝ)^(m+(depth j-m)) := by
      rw [pow_add,mul_left_comm,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul (by exact_mod_cast hq)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) (by positivity)

theorem passes : Estimates (fun _ ↦ test) := by
  refine ⟨fun _ s t ↦ ⟨(range_test s t).1,(range_test s t).2,zero_test _⟩,mass_small,?_⟩
  intro Q
  refine ⟨_,scaled Q DiscreteGaussianTail.half_pow_negligible,fun j ↦ ⟨?_,?_⟩⟩
  · intro m hm
    exact mixed_mono _ _ _ (all_mixed _ _) (shortfall j m _ hm)
  intro f hf book pick
  exact (menu f hf book pick).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (lower j).1) (Nat.cast_nonneg _))

theorem large_diagonal (j : ℕ) : (1/2:ℝ) ≤ |signedMean (test (n := dimension j)) 1| := by
  rw [diagonal]
  have he : (1/2:ℝ)^(dimension j) ≤ (1/2:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := dimension_ge j; omega)
  exact le_trans (by linarith) (le_abs_self _)

theorem insufficient :
    ¬ (∀ F : Table, Estimates F →
      negligible (fun j ↦ ENNReal.ofReal |signedMean (F j) 1|)) := by
  intro h
  have ht := (negligible_ofReal_iff (fun _ ↦ abs_nonneg _)).mp (h _ passes) 0
  simp only [pow_zero,one_mul] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  exact (not_lt.mpr (large_diagonal j)) hj

end Limit

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
