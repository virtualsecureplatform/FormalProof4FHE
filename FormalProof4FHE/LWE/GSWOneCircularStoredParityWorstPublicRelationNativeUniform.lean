import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeSIS

/-! # Uniformity and preservation of short relations for the native projection -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

theorem seed_exception :
    (expectation ($ᵗ Seeds k) fun H ↦
      if ¬ Tensor.Difference.coversAll H then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  let bad := fun H : Seeds k ↦ ¬ Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ Seeds k].toReal ≤ Real.sqrt ((modulus k:ℝ)^dimension k / 2^publicSamples k) := by
    simpa only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  have he : Pr[bad | $ᵗ Seeds k].toReal =
      expectation ($ᵗ Seeds k) (fun H ↦ if bad H then (1:ℝ) else 0) := by
    rw [probEvent_eq_sum_fintype_ite,ENNReal.toReal_sum]
    · unfold expectation
      apply Finset.sum_congr rfl
      intro H _
      by_cases hh : bad H <;> simp [hh]
    intro H _
    split
    · exact probOutput_ne_top
    · exact ENNReal.zero_ne_top
  rw [← he]
  refine hb.trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hm : modulus k ^ dimension k * 2^(2*k) ≤ 2^publicSamples k := by
    unfold modulus
    rw [← pow_mul,← pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    unfold publicSamples GSWQuadraticPreimageParameters.growth
    rw [add_mul,one_mul,mul_comm (dimension k)]
    omega
  exact_mod_cast hm


variable (D : Challenge k → Observation k → Prop)

noncomputable def joint :=
  expectation ($ᵗ Seeds k) fun H ↦ expectation (key s) fun X ↦
    if D (challenge k H X) (redact k X) then (1:ℝ) else 0

noncomputable def productRate :=
  expectation ($ᵗ Challenge k) fun C ↦ expectation (key s) fun X ↦
    if D C (redact k X) then (1:ℝ) else 0

theorem split_uniform (F : Challenge k → ℝ) :
    expectation ($ᵗ Challenge k) F =
    expectation ($ᵗ Seeds k) (fun H ↦ expectation ($ᵗ Output k) fun y ↦
      F (assemble k (H,y))) := by
  simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← Fintype.expect_equiv (assemble k) (fun p ↦ F ((assemble k) p)) F (fun _ ↦ rfl)]
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem native_uniform :
    |joint k s D - productRate k s D| ≤ separation k := by
  unfold joint productRate
  rw [split_uniform]
  refine bounded_mean ($ᵗ Seeds k) _ _ Tensor.Difference.coversAll (toll_pos k)
    (seed_exception k) ?_ ?_ ?_
  · exact fun H ↦ event_range (key s) (fun X ↦ D (challenge k H X) (redact k X))
  · intro H
    constructor
    · conv_lhs => rw [← expectation_const ($ᵗ Output k) (0:ℝ)]
      exact Span.mono_E _ fun y ↦ (event_range (key s)
        (fun X ↦ D (assemble k (H,y)) (redact k X))).1
    conv_rhs => rw [← expectation_const ($ᵗ Output k) (1:ℝ)]
    exact Span.mono_E _ fun y ↦ (event_range (key s)
      (fun X ↦ D (assemble k (H,y)) (redact k X))).2
  intro H hh
  simpa only [translated,independentMean,add_zero,challenge] using!
    conditional_uniform k s H (fun y ↦ D (assemble k (H,y))) hh

theorem projection_eq (H : Seeds k) (X : Batch k) :
    (Matrix.of (challenge k H X))ᵀ = (Matrix.of H)ᵀ * System.table k X := by
  ext i j
  rw [Matrix.mul_apply]
  rcases j with _|j|j
  · change (X.2 ∘ row ᵥ* Matrix.of H) i = ∑ l, H l i * X.2 (row l)
    simp [vecMul,dotProduct,mul_comm]
  · change -((X.1 j ∘ row ᵥ* Matrix.of H) i) = ∑ l, H l i * -X.1 j (row l)
    simp [vecMul,dotProduct,mul_comm]
  · change -H j i = ∑ l, H l i * -(1 : Matrix (Fin pub) (Fin pub) R) l j
    simp [Matrix.one_apply]

def solves (C : Challenge k) (y : System.Vec k) :=
  y ≠ 0 ∧ (∀ i, (centeredRepr (y i)).natAbs ≤ E) ∧ (Matrix.of C)ᵀ *ᵥ y = 0

theorem preserve (H : Seeds k) (X : Batch k) (y : System.Vec k)
    (h : System.validVec k X y) : solves k (challenge k H X) y := by
  refine ⟨h.1,h.2.1,?_⟩
  rw [projection_eq,← Matrix.mulVec_mulVec,h.2.2,Matrix.mulVec_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
