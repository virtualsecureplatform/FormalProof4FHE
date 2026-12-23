import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPrefixFamily

/-! # A wrong secret gives uniform residuals over the masks -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}


open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

def maskNear (s t : Secret k) (b : ℕ) (C : Coefficients k) :=
  ∀ j, closeRow k b t j (plainCut k C s 0 j)

theorem noise_absorbed (s t : Secret k) (i : Fin N) (hi' : s i ≠ t i)
    (e : NoiseT) (C : Coefficients k) :
    maskNear k s t m (C + fun j ↦ Pi.single i (if s i then e j else -e j)) ↔
      ∀ j, closeRow k m t j (plainCut k C s e j) := by
  apply forall_congr'
  intro j
  have he : residual k t (productBit k t j)
      (plainCut k (C + fun a ↦ Pi.single i (if s i then e a else -e a)) s 0 j) =
      residual k t (productBit k t j) (plainCut k C s e j) := by
    simp only [residual,plainCut,cutSystem,Pi.add_apply,Pi.zero_apply,dotProduct_sub,
      dotProduct_add,dotProduct_single]
    cases hs : s i <;> cases ht : t i <;> simp [binaryEmbed,hs,ht] at hi' ⊢; abel
  simp only [closeRow,rowResidue,he]

private theorem equi_shift {A : Type} [Fintype A] [AddCommGroup A] (d : A)
    (P R : A → Prop) [DecidablePred P] [DecidablePred R]
    (h : ∀ x, P (x+d) ↔ R x) :
    (𝔼 x, if P x then (1:ℝ) else 0) = 𝔼 x, if R x then (1:ℝ) else 0 := by
  symm
  apply Fintype.expect_equiv (Equiv.addRight d)
  intro x
  have hx : P (Equiv.addRight d x) ↔ R x := h x
  simp only [hx]

theorem near_uniform (s t : Secret k) (hne : s ≠ t) (b : ℕ) :
    (𝔼 C, if maskNear k s t b C then (1:ℝ) else 0) =
      𝔼 X : System k, if ∀ j, closeRow k b t j (X j) then (1:ℝ) else 0 := by
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hne
  let G := fun X : System k ↦ if ∀ j, closeRow k b t j (X j) then (1:ℝ) else 0
  have he : (𝔼 X, G X) = 𝔼 x, G (uniformCutRows k s x) :=
    (Fintype.expect_equiv (uniformCutRows k s) _ G (fun _ ↦ rfl)).symm
  change _ = 𝔼 X, G X
  rw [he,← Finset.univ_product_univ,Finset.expect_product]
  conv_lhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := NoiseT))
    (𝔼 C, if maskNear k s t b C then (1:ℝ) else 0)]
  apply Finset.expect_congr rfl
  intro e _
  let z : Coefficients k := fun j ↦ Pi.single i (if s i then e j else -e j)
  exact equi_shift z (maskNear k s t b)
    (fun C ↦ ∀ j, closeRow k b t j (uniformCutRows k s (e,C) j))
    (noise_absorbed k s t i hi' e)

theorem near_small (s t : Secret k) (hne : s ≠ t) (b : ℕ) (hb : (4*b+2)*2 ≤ radixSize k) :
    (𝔼 C, if maskNear k s t b C then (1:ℝ) else 0) ≤ 1/2^E₀ := by
  let a := (Fintype.equivFin (Edge k)).symm
  have he (X : System k) : (∀ j, closeRow k b t j (X j)) ↔ aligns k b t a.toEmbedding X := by
    exact ⟨fun h j ↦ h (a j),fun h j ↦ by simpa using h (a.symm j)⟩
  rw [near_uniform k s t hne b]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hc := aligned_count k b 2 hb t a.toEmbedding
  rw [Fintype.card_subtype] at hc
  exact_mod_cast hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
