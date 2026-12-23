import FormalProof4FHE.LWE.GSWOneCircularWeightedStability

/-! # Only the weighted internal pairs remain in the matrix error comparison -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Pairs
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden)
open Extract.Internal (pad observer)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open TFHE.Native.KeySwitchRecovery (mem_support_mOfFn_apply)

variable {q n : ℕ} [NeZero q]
local notation "N" => n.choose 2
def top (s : Bits n) (E : Errors q n (n.choose 2)) :=
  binaryEmbed s ᵥ* rows (FreeMask.split E).2

def bottom (a : ℕ) (s : Bits n) (E : Errors q n (n.choose 2)) :=
  signal a s ᵥ* (FreeMask.split E).1

omit [NeZero q] in
theorem parts (a : ℕ) (s : Bits n) (E : Errors q n (n.choose 2)) :
    features a s ᵥ* E = top s E + bottom a s E := by
  simpa only [Equiv.symm_apply_apply, top, bottom] using linear a s (FreeMask.split E)

theorem top_bound (s : Bits n) (E : Errors q n (n.choose 2)) (B : ℕ)
    (he : ∀ i j, (LatticeCrypto.centeredRepr (E i j)).natAbs ≤ B) (j : Index n) :
    (LatticeCrypto.centeredRepr (top s E j)).natAbs ≤ n * B := by
  let u : Table (ZMod q) n := fun i ↦ E (finSumFinEquiv (.inl i)) j
  have h : top s E j = mix u (fun _ : Fin 1 ↦ s) 0 := by
    simp only [top, vecMul, dotProduct, binaryEmbed, mix, LeftoverHash.binarySubsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ht : s i = true <;> simp [ht]
    rfl
  rw [h]
  exact mix_bound u B (fun i ↦ he _ _) _ _

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "Etable" => Errors Q D R
local notation "Z" => matrixErrorSampler (dimension k + R) R (narrow k)
local notation "Wide" => MixedBasis.floodCost k

theorem supported (E : Etable) (h : E ∈ support Z) (i : Fin (dimension k + R)) (j : Fin R) :
    (LatticeCrypto.centeredRepr (E i j)).natAbs ≤ narrowPrecision k := by
  unfold matrixErrorSampler at h
  rw [support_map] at h
  obtain ⟨F,hF,rfl⟩ := h
  exact narrow_support_bound k _ (mem_support_mOfFn_apply _ _ _
    (mem_support_mOfFn_apply _ _ F hF i) j)

theorem small_error (e : Vec Q R) (he : e ∈ support (ProbComp.sampleIID R (narrow k)))
    (j : Fin R) : (LatticeCrypto.centeredRepr (e j)).natAbs ≤ Stability.budget k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have : 0 < scale k := by unfold scale; omega
  exact (narrow_support_bound k _ (mem_support_mOfFn_apply _ _ e he j)).trans
    (Nat.le_mul_of_pos_left _ (by rw [hn]; positivity))

noncomputable def game (full : Bool) := do
  let C ← $ᵗ Seed Q D (size k)
  let s ← $ᵗ Bits (hidden k)
  let H ← $ᵗ Matrix (Fin (size k)) (Index D) (ZMod Q)
  let E ← Z
  let x := pad (L k) s
  let b := hash (cutoff k) C x ᵥ* H
  observer O L k (C * H + E, if full then b + bottom (cutoff k) x E else b)

noncomputable def gap :=
  (game O L k true).boolDistAdvantage (game O L k false)

theorem noisy_le (hk : 29 ≤ k) :
    tvDist (Internal.noisy (cutoff k) (L k) (narrow k) (observer O L k) (size k))
      (game O L k true) ≤ Wide + Wide := by
  simp only [Internal.noisy, game, ite_true]
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const'
  intro s
  apply tvDist_bind_left_le_const'
  intro H
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID R (narrow k)) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he
  apply tvDist_bind_left_le_const
  intro E hE
  refine (tvDist_triangle _ _ _).trans (add_le_add
    (Stability.observer_shift k O L hk _ _ e (small_error k e he)) ?_)
  rw [parts, add_comm (top _ _), ← add_assoc]
  exact Stability.observer_shift k O L hk _ _ _
    (top_bound _ E _ (supported k E hE))

theorem clean_le (hk : 29 ≤ k) :
    tvDist (Internal.clean (cutoff k) (L k) (narrow k) (observer O L k) (size k))
      (game O L k false) ≤ Wide := by
  simp only [Internal.clean, LeftoverHash.hashed, post, finish, game, bind_assoc, pure_bind,
    Bool.false_eq_true, ite_false]
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const'
  intro s
  apply tvDist_bind_left_le_const'
  intro H
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID R (narrow k)) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he
  apply tvDist_bind_left_le_const'
  intro E
  exact Stability.observer_shift k O L hk _ _ e (small_error k e he)

theorem comparison (hk : 29 ≤ k) :
    |Internal.target O L k - gap O L k| ≤ (Wide + Wide) + Wide := by
  have hn := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (noisy_le O L k hk)
  have hc := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (clean_le O L k hk)
  unfold Internal.target Internal.remaining gap ProbComp.boolDistAdvantage
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [show ∀ w x y z : ℝ, w-x-(y-z) = (w-y)-(x-z) from by intros; ring]
  exact (abs_sub _ _).trans (add_le_add hn hc)

theorem negligible_difference :
    negligible (fun k ↦ ENNReal.ofReal |Internal.target O L k - gap O L k|) := by
  have hw := MixedBasis.flood_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hw hw) hw)
  filter_upwards [Filter.eventually_ge_atTop 29] with k hk
  exact ENNReal.ofReal_le_ofReal (comparison O L k hk)

attribute [local instance] Retain.full_ne

theorem circular_iff_pairs
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (ht : negligibleTest (Internal.short O L)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (gap O L k)) := by
  rw [Internal.circular_iff_internal O L hz hr hi ht]
  have h := negligible_difference O L
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (Internal.target O L k - gap O L k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (Internal.target O L k - gap O L k)])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Pairs
