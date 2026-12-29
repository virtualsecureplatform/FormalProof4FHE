import FormalProof4FHE.LWE.GSWOneCircularResidueChoiceSecurity

/-! # Adding arbitrary columns to a subset sum seed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows)
open RoundTriangle (Report maskWidth tail)
open VectorOnly (useRange)

open GSWQuadraticPreimageGSW
open TableSeed (penalty)
open Recycle (mix)
open UpperChoice (Coins)
open ResidueChoice (rateGood)

/-! ## Factoring the subset sums over a chosen set of columns and its complement -/

section

variable {G : Type} {n a b m : ℕ}
local notation "Partition" => (Fin a ⊕ Fin b) ≃ Fin n
local notation "C" r:arg => Recycle.Coins r m
local notation "Seed" r:arg => Recycle.Table G r
local notation "cm" => C a × C b

def take {α : Type} (e : Partition) (X : Fin n → α) : Fin a → α :=
  fun i ↦ X (e (Sum.inl i))

def rest {α : Type} (e : Partition) (X : Fin n → α) : Fin b → α :=
  fun i ↦ X (e (Sum.inr i))

def separate {α : Type} (e : Partition) : (Fin n → α) ≃ (Fin a → α) × (Fin b → α) :=
  (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def divide (e : Partition) : C n ≃ cm where
  toFun c := (fun j ↦ take e (c j),fun j ↦ rest e (c j))
  invFun p j := (separate e).symm (p.1 j,p.2 j)
  left_inv c := funext fun j ↦ (separate e).symm_apply_apply (c j)
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · exact congrArg Prod.fst ((separate e).apply_symm_apply (p.1 j,p.2 j))
    exact congrArg Prod.snd ((separate e).apply_symm_apply (p.1 j,p.2 j))

variable [AddCommGroup G]

theorem parts (e : Partition) (X : Seed n) (c : C n) :
    mix X c = mix (take e X) (divide e c).1 + mix (rest e X) (divide e c).2 := by
  funext j
  change (∑ i, if c j i then X i else 0) = _
  rw [← e.sum_comp (fun i ↦ if c j i then X i else 0),Fintype.sum_sum_type]
  rfl

theorem joined (e : Partition) (X : Seed n) (c : C a) (d : C b) :
    mix X ((divide e).symm (c,d)) = mix (take e X) c + mix (rest e X) d := by
  rw [parts e,Equiv.apply_symm_apply]

theorem law (e : Partition) (X : Seed n) :
    evalDist (mix X <$> ($ᵗ C n)) =
      evalDist ((mix (take e X) <$> ($ᵗ C a)) >>=
        fun s ↦ (fun d ↦ s + mix (rest e X) d) <$> ($ᵗ C b)) := by
  rw [map_eq_bind_pure_comp,
    ← evalDist_bind_bijective_uniform_cross (divide e).symm (divide e).symm.bijective,
    evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [map_eq_bind_pure_comp,bind_assoc,LawfulMonad.pure_bind,Function.comp_def,joined]

end

/-! ## Extending a subset sum seed by any additional columns costs nothing -/

section

variable {G : Type} {n a b m : ℕ}
local notation "Partition" => (Fin a ⊕ Fin b) ≃ Fin n
local notation "C" r:arg => Recycle.Coins r m
local notation "Seed" r:arg => Recycle.Table G r
local notation "Out" => Recycle.Table G m

variable [AddCommGroup G] [SampleableType G]

theorem uniform (X : Seed b) :
    evalDist (($ᵗ Out) >>= fun s ↦ (fun c ↦ s + mix X c) <$> ($ᵗ C b)) =
      evalDist ($ᵗ Out) := by
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  rw [evalDist_bind_bind_swap]
  conv_rhs =>
    rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ C b)
      (by simp) ($ᵗ Out)]
  refine evalDist_bind_congr' _ fun c ↦ ?_
  simpa only [map_eq_bind_pure_comp,Function.comp_def] using!
    evalDist_map_bijective_uniform_cross (Out) _ (Equiv.addRight (mix X c)).bijective

theorem extend (e : Partition) (X : Seed n) :
    penalty m X ≤ penalty m (take e X) := by
  have h := tvDist_bind_right_le (fun s : Out ↦
    (fun c ↦ s + mix (rest e X) c) <$> ($ᵗ C b)) (mix (take e X) <$> ($ᵗ C a)) ($ᵗ Out)
  unfold penalty tvDist
  unfold tvDist at h
  rw [law e]
  rw [uniform] at h
  exact h

variable [Fintype G]

omit [AddCommGroup G] [SampleableType G] in
theorem projection [Nonempty G] (e : Partition) (f : Seed a → ℝ) :
    (𝔼 X : Seed n, f (take e X)) = 𝔼 Y, f Y := by
  have h := Fintype.expect_equiv (separate (α := G) e)
    (fun X ↦ f (take e X)) (fun Y ↦ f Y.1) (fun _ ↦ rfl)
  rw [h,NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]

variable [DecidableEq G]

theorem bound (e : Partition) :
    (𝔼 X : Seed n, penalty m (take e X)) ≤ Recycle.cost a m (Fintype.card G) := by
  rw [projection e (fun Y ↦ penalty m Y)]
  exact TableSeed.average

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
