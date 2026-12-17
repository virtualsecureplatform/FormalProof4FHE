import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyBit

/-! # Hashing the hidden body bits into a native SIS instance -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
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

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

def errors (X : Batch k) : vec := (X.2 - binaryEmbed s ᵥ* X.1) ∘ row

def syndrome (X : Batch k) (H : Seeds k) := errors k s X ᵥ* Matrix.of H

def instanceOf (X : Batch k) (H : Seeds k) (A : Padding k) :=
  assemble k (H,A,syndrome k s X H)

theorem syndrome_write (X : Batch k) (u : Flags k) (H : Seeds k) :
    syndrome k s (write k X u) H =
    syndrome k s (visible k X) H + binarySubsetSum H u := by
  have he : errors k s (write k X u) = errors k s (visible k X) + binaryEmbed u := by
    funext j
    simp only [errors,Function.comp_apply,Pi.sub_apply,Pi.add_apply,visible,at_row]
    change put k _ _ - (binaryEmbed s ᵥ* X.1) (row j) =
      put k _ false - (binaryEmbed s ᵥ* X.1) (row j) + _
    simp only [put,digit,binaryEmbed,Bool.false_eq_true,ite_false]
    abel
  rw [syndrome,he,add_vecMul,syndrome]
  congr 1
  funext j
  simp [vecMul,dotProduct,binaryEmbed,binarySubsetSum,Finset.sum_apply,ite_apply,ite_mul]

theorem average_loss :
    (expectation ($ᵗ Seeds k) fun H ↦ 2 * Tensor.loss H) ≤ (1/2:ℝ)^k := by
  rw [expectation_const_mul]
  have ha : expectation ($ᵗ Seeds k) Tensor.loss ≤
      Real.sqrt ((modulus k:ℝ)^N / 2^pub) / 2 := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using!
      Tensor.average_loss (G := V) pub
  refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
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



theorem event_le (H : Seeds k) (y : V) (P : (Fin N → R) → Prop) :
    (expectation ($ᵗ Flags k) fun u ↦ if P (y + binarySubsetSum H u) then (1:ℝ) else 0) ≤
      (expectation ($ᵗ V) fun v ↦ if P v then (1:ℝ) else 0) + 2 * Tensor.loss H := by
  let f := fun v ↦ if P (y + v) then (1:ℝ) else 0
  have he : (expectation ($ᵗ V) fun v ↦ if P v then (1:ℝ) else 0) = expectation ($ᵗ V) f := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    exact congrArg (fun x : ℝ ↦ x / _) (Equiv.sum_comp (Equiv.addLeft y)
      (fun v ↦ if P v then (1:ℝ) else 0)).symm
  rw [he,← sub_le_iff_le_add']
  change (expectation ($ᵗ Flags k) fun u ↦ f (binarySubsetSum H u)) - _ ≤ _
  rw [← expectation_map,Tensor.loss,tvDist_eq_half_sum_abs]
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  ring_nf
  refine Finset.sum_le_sum fun v _ ↦ ?_
  unfold f
  split <;> simp
  apply sub_le_iff_le_add.mp
  exact le_abs_self _

theorem hash_bound (X : Batch k) (D : Challenge k → Prop) :
    (expectation ($ᵗ Seeds k) fun H ↦ expectation ($ᵗ Padding k) fun A ↦
      expectation ($ᵗ Flags k) fun u ↦
        if D (instanceOf k s (write k X u) H A) then (1:ℝ) else 0) ≤
      (expectation ($ᵗ Challenge k) fun C ↦ if D C then (1:ℝ) else 0) + (1/2:ℝ)^k := by
  rw [split_uniform]
  refine le_trans ?_ (add_le_add le_rfl (average_loss k))
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  have he (F : Output k → ℝ) : expectation ($ᵗ Output k) F =
      expectation ($ᵗ Padding k) (fun A ↦ expectation ($ᵗ V) fun y ↦ F (A,y)) := by
    simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [← Finset.univ_product_univ,Finset.expect_product]
  rw [he,← expectation_const ($ᵗ Padding k) (2 * Tensor.loss H),← expectation_add]
  apply Span.mono_E
  intro A
  simp only [instanceOf,syndrome_write]
  exact event_le k H (syndrome k s (visible k X) H) (fun y ↦ D (assemble k (H,A,y)))

variable (D : Batch k → Challenge k → Prop)

noncomputable def joint :=
  expectation ($ᵗ Seeds k) fun H ↦ expectation ($ᵗ Padding k) fun A ↦
    expectation (key s) fun X ↦ if D (visible k X) (instanceOf k s X H A) then (1:ℝ) else 0

theorem joint_bound :
    joint k s D ≤ (expectation (key s) fun X ↦ expectation ($ᵗ Challenge k) fun C ↦
      if D (visible k X) C then (1:ℝ) else 0) + (1/2:ℝ)^k + slack k := by
  let L := fun H A X u ↦ if D (visible k X) (instanceOf k s (write k X u) H A) then (1:ℝ) else 0
  refine le_trans (b := (expectation ($ᵗ Seeds k) fun H ↦ expectation ($ᵗ Padding k) fun A ↦
    expectation (key s) fun X ↦ expectation ($ᵗ Flags k) (L H A X)) + slack k) ?_ ?_
  · rw [← expectation_const ($ᵗ Seeds k) (slack k),← expectation_add]
    apply Span.mono_E
    intro H
    rw [← expectation_const ($ᵗ Padding k) (slack k),← expectation_add]
    apply Span.mono_E
    intro A
    simpa only [L,visible,overwrite] using!
      resample k s (fun X ↦ D (visible k X) (instanceOf k s X H A))
  refine add_le_add_left ?_ _
  have he (H) : (expectation ($ᵗ Padding k) fun A ↦
      expectation (key s) fun X ↦ expectation ($ᵗ Flags k) (L H A X)) =
      expectation (key s) fun X ↦ expectation ($ᵗ Padding k) fun A ↦
        expectation ($ᵗ Flags k) (L H A X) := swap _ _ _
  simp_rw [he]
  rw [swap ($ᵗ Seeds k),← expectation_const (key s) ((1/2:ℝ)^k),← expectation_add]
  exact Span.mono_E _ fun X ↦ hash_bound k s X (D (visible k X))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
