import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixWitness

/-! # Reducing the modulus of the full fresh batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)
local notation "col" => collisions (index k) Rad

theorem low_margin (hk : 3 ≤ k) :
    (𝔼 A : A₀, col A) ≤ (1/2:ℝ)^k := by
  refine (count_bound (index k) Rad).trans ?_
  have hp : 0 < Rad := by unfold radius; positivity
  have hq : 0 < D := by unfold radixSize; positivity
  have he : 2^(k-2) * (2*(Rad + Rad)+1) ≤ D := by
    have hd : D = 2^(scale k) * Rad := by rw [radix_size k (by omega),two_mul,pow_add]; rfl
    rw [hd,show scale k = k-2+3 by unfold scale; omega,pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by norm_num; omega)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_right_comm,← pow_add]
  exact_mod_cast (Nat.mul_le_mul_right ((2*(Rad + Rad)+1)^r)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (enough k hk))).trans
    (by rw [pow_mul,← mul_pow]; exact Nat.pow_le_pow_left he _)

theorem low_separated (X : SmallBatch) (t : Secret k)
    (hs : lowAccepts k s X) (ht : lowAccepts k t X) (hne : s ≠ t) :
    1 ≤ col X.1 := by
  have hc : Close (index k) Rad X.1 s t := by
    refine ⟨hne,fun j ↦ ?_⟩
    have h := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (ht j) (hs j))
    simp only [lowResidual,Function.comp_apply,Pi.sub_apply,sub_sub_sub_cancel_left] at h
    exact h
  unfold collisions
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ s))
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ t))
    · rw [ite_eq_left hc]
    split <;> norm_num
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem low_average (hk : 3 ≤ k) :
    (expectation (smallKey k s) fun X ↦ col X.1) ≤ (1/2:ℝ)^k := by
  simp only [smallKey,Span.bind_E,expectation_pure]
  have he (A : A₀) : expectation E (fun _ ↦ col A) = col A := expectation_const _ _
  simp_rw [he]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact low_margin k hk


noncomputable def radixJoint :=
  expectation ($ᵗ LowSeed k) fun H ↦ expectation ($ᵗ Secret k) fun a ↦
    expectation (smallKey k a) fun X ↦
      if LowSolves k (projectLow k H X) (lowCandidate k (g X) X) then (1:ℝ) else 0

theorem radix_score :
    radixJoint k g = expectation ($ᵗ Secret k) fun a ↦ expectation (smallKey k a)
      fun X ↦ if lowAccepts k (g X) X then (1:ℝ) else 0 := by
  simp only [radixJoint,low_solves_iff,expectation_const]

private theorem radix_mono {Y : Type} [Fintype Y] (μ : ProbComp Y) {U V : Y → ℝ}
    (h : ∀ y ∈ support μ, U y ≤ V y) : expectation μ U ≤ expectation μ V := by
  unfold expectation
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ support μ
  · exact mul_le_mul_of_nonneg_left (h y hy) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hy]

set_option maxHeartbeats 800000 in
theorem radix_comparison (hk : 3 ≤ k) :
    smallWins k g ≤ radixJoint k g ∧ radixJoint k g ≤ smallWins k g + (1/2:ℝ)^k := by
  let U := fun (a : Secret k) (X : SmallBatch) ↦
    @ite ℝ (g X = a) (Classical.propDecidable _) 1 0
  let V := fun X : SmallBatch ↦ if lowAccepts k (g X) X then (1:ℝ) else 0
  have hb (a : Secret k) (X : SmallBatch) (hx : X ∈ support (smallKey k a)) :
      U a X ≤ V X ∧ V X ≤ U a X + col X.1 := by
    have hn : 0 ≤ col X.1 := by
      unfold collisions
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
    have hs := correct_low k a X hx
    by_cases ht : g X = a
    · simp only [U,V,ht,ite_true,hs]
      exact ⟨le_rfl,le_add_of_nonneg_right hn⟩
    simp only [U,V,ht,ite_false,zero_add]
    split
    · next h => exact ⟨zero_le_one,low_separated k a X _ hs h (Ne.symm ht)⟩
    exact ⟨le_rfl,hn⟩
  have ha (a : Secret k) :
      expectation (smallKey k a) (U a) ≤ expectation (smallKey k a) V :=
    radix_mono (smallKey k a) (U := U a) (V := V) fun X hx ↦ (hb a X hx).1
  have hc (a : Secret k) : expectation (smallKey k a) V ≤
      expectation (smallKey k a) (U a) + (1/2:ℝ)^k := by
    refine le_trans ?_ (add_le_add le_rfl (low_average k a hk))
    rw [← expectation_add]
    exact radix_mono (smallKey k a) (U := V) (V := fun X ↦ U a X + col X.1)
      fun X hx ↦ (hb a X hx).2
  rw [radix_score,smallWins]
  constructor
  · exact Span.mono_E ($ᵗ Secret k) ha
  rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k),← expectation_add]
  exact Span.mono_E ($ᵗ Secret k) hc

theorem circular_iff_radix_joint (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j),
      (∀ j, SmallFits j (G j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (radixJoint j (G j))) := by
  rw [circular_iff_radix hl]
  constructor
  · intro h P G hg
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P G hg)
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact ENNReal.ofReal_le_ofReal (radix_comparison j (G j) hj).2
  intro h P G hg
  refine negligible_of_eventuallyLE ?_ (h P G hg)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (radix_comparison j (G j) hj).1

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
