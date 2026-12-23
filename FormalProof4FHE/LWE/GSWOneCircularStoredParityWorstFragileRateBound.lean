import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRate

/-! # Charging unrestricted candidates to efficient tag predictions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

variable (τ : Tags k) (u : Readers k)

theorem frequent_le (m : ℕ) :
    mass k (Frequent k τ u m) ≤ (m:ℝ) * (𝔼 a, mass k (someTag k τ u a)) := by
  unfold mass
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  unfold expectation
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.mul_expect,mul_left_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hp : 0 ≤ 𝔼 a, if someTag k τ u a s X then (1:ℝ) else 0 := by
    apply Finset.expect_nonneg
    intro a _
    split <;> norm_num
  dsimp only
  split
  next h => exact h
  exact mul_nonneg (Nat.cast_nonneg _) hp

theorem explain_bound (m : ℕ) (h : Explains k f τ u m) :
    wins k f ≤ (1/2:ℝ)^k + (m:ℝ) * (𝔼 a, mass k (someTag k τ u a)) := by
  have he : (𝔼 s : Secret k, if Swap.fallback k = s then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
    have hl : k ≤ dimension k := le_trans (show k ≤ depth k by unfold depth scale; nlinarith)
      (depth_le k)
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl)
    rw [Fintype.expect_eq_sum_div_card]
    simp [Secret,Bits,one_div]
  refine le_trans ?_ (add_le_add he (frequent_le k τ u m))
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    mass,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  conv_rhs => lhs; rw [← expectation_const (fixedKey s) (if Swap.fallback k = s then (1:ℝ) else 0)]
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases hs : f (save X) = s
  · have hh := h X
    rw [hs] at hh
    rcases hh with rfl | hp
    · simp [hs]
      split <;> norm_num
    simp [hs,hp]
    split <;> norm_num
  simp [hs]
  split_ifs <;> norm_num

variable (B P : Polynomial ℕ) (F : ∀ j, Guess j) (T : ∀ j, Tags j) (U : ∀ j, Readers j)
  (ht : ∀ j i, BalancedTag (T j i)) (hu : ∀ j i, Reads j (U j i) (B.eval j))
  (hc : ∀ j, Explains j (F j) (T j) (U j) (P.eval j))
include ht hu hc

theorem explain_secure (hl : Hard depth) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (explain_bound j _ _ _ _ (hc j)))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      (scaled P (some_secure B T U ht hu hl)))

theorem projected_rate (hl : Hard depth) :
    negligible (fun j ↦ ENNReal.ofReal (BinaryMatrix.success j (F j))) := by
  apply (BinaryMatrix.equivalent F).mp
  apply (Relation.equivalent F).mp
  apply (Planted.equivalent F).mp
  choose a ha using fun j ↦ Homogeneous.backward j (F j)
  let G := fun j ↦ Homogeneous.erase j (F j) (a j)
  choose i hi using fun j ↦ Equation.choose_reverse j (G j)
  let H := fun j ↦ Equation.reverse j (G j) (i j)
  let V := fun j ↦ pullReaders j (U j) (eraseMap j (a j))
  let W := fun j ↦ pullReaders j (V j) (Carry.edit j (Carry.roll j (i j)))
  have hs (j) : Explains j (H j) (T j) (W j) (P.eval j) :=
    rate_edit j _ _ _ (rate_erase j _ _ _ (hc j) _) _
  have he : negligible (fun j ↦ ENNReal.ofReal (wins j (H j))) := by
    refine explain_secure (queryPoly (queryPoly (Homogeneous.Gates.budget B))) P H T W ht ?_ hs hl
    intro j l b
    exact Equation.Gates.undo j (erase_reads j (U j) (a j) l (hu j l) b) (i j)
  refine Homogeneous.Gates.transfer (h := fun j ↦ Equation.success j (G j)) ?_ ha
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (Tangent.Clique.Direct.Flip.Original.size+2))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,size_eq,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hi j hj)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
