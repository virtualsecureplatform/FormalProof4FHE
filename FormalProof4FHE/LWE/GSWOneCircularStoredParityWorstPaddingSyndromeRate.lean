import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSyndrome

/-! # Uniform matrix search for the correlated error vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

theorem matrix_mass {q L : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]
    (hd : q = 2^L) (hl : 0 < L) (F : (Matrix I I (ZMod q)) → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ U, 0 ≤ F U) (hu : ∀ U, IsUnit U → r ≤ F U) :
    r ≤ (((Fintype.card I):ℝ)+1) * 𝔼 U, F U := by
  let e := Matrix.reindexRingEquiv (ZMod q) (Fintype.equivFin I).symm
  have h : (𝔼 U, F U) = 𝔼 V₁, F (e V₁) :=
    (Fintype.expect_equiv e.toEquiv (fun V₁ ↦ F (e V₁)) F (fun _ ↦ rfl)).symm
  rw [h]
  let G := fun V₁ ↦ F (e V₁)
  have hc : (Fintype.card (Tensor.Frame.Leading.Sq q (Fintype.card I)) : ℝ) ≤
      (((Fintype.card I):ℝ)+1) * (Fintype.card (Tensor.Frame.Leading.Sq q (Fintype.card I))ˣ : ℝ) := by
    exact_mod_cast Tensor.Frame.Leading.fraction hd hl (Fintype.card I)
  let V₁ := Finset.univ.image (fun u : (Tensor.Frame.Leading.Sq q (Fintype.card I))ˣ ↦ u.val)
  have hv : V₁.card = Fintype.card (Tensor.Frame.Leading.Sq q (Fintype.card I))ˣ :=
    (Finset.card_image_of_injective _ (fun _ _ h ↦ Units.ext h)).trans Finset.card_univ
  have hs : (Fintype.card (Tensor.Frame.Leading.Sq q (Fintype.card I))ˣ : ℝ) * r ≤ ∑ U, G U := by
    rw [← hv,← nsmul_eq_mul,← Finset.sum_const]
    refine le_trans (b := ∑ U ∈ V₁, G U) (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun U _ _ ↦ hf (e U)))
    intro U hU
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
    exact hu _ (u.isUnit.map e)
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm r]
  exact (mul_le_mul_of_nonneg_right hc hr).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity))

theorem edge_mass (hk : 1 ≤ k) (F : (MatE) → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ U, 0 ≤ F U) (hu : ∀ U, IsUnit U → r ≤ F U) :
    r ≤ ((E₀:ℝ)+1) * 𝔼 U, F U := by
  have hd : D*D = 2^(2*scale k+2*scale k) := by
    rw [Disclosure.Selective.Counts.radix_size k hk,pow_add]
  exact matrix_mass hd (by unfold scale; omega) F r hr hf hu

def inverts (g : System k → Secret k) (b : ℕ) (A : MatA) (U : MatE) :=
  ∀ x : ErrorInput k, (∀ p, (mag (x.2 p)).natAbs ≤ b) →
    preimage k g A U (syndrome k A U x) = x

noncomputable def inversion (g : System k → Secret k) (b : ℕ) :=
  𝔼 U : MatE, 𝔼 A : MatA, if inverts k g b A U then (1:ℝ) else 0

set_option maxHeartbeats 600000 in
theorem inversion_lower (hk : 1 ≤ k) (g : System k → Secret k) (b : ℕ) :
    1 - equationRisk k g b ≤ ((E₀:ℝ)+1) * inversion k g b := by
  have hr : 1 - equationRisk k g b =
      𝔼 C : Coefficients k, if decodes k g b C then (1:ℝ) else 0 := by
    rw [equationRisk,← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ),
      ← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro C _
    split <;> norm_num
  rw [hr]
  refine edge_mass k hk (fun U ↦ 𝔼 A : MatA, if inverts k g b A U then (1:ℝ) else 0) _ ?_ ?_ ?_
  · apply Finset.expect_nonneg
    intro C _
    split <;> norm_num
  · intro U
    apply Finset.expect_nonneg
    intro C _
    split <;> norm_num
  intro U hu
  rw [← Fintype.expect_equiv (basisEquiv k U hu)
    (fun C ↦ if decodes k g b (basis k C U) then (1:ℝ) else 0)
    (fun C ↦ if decodes k g b C then (1:ℝ) else 0) (fun _ ↦ rfl)]
  apply Finset.expect_le_expect
  intro C _
  by_cases h : decodes k g b (basis k C U)
  · have h' : inverts k g b C U := preimage_correct k g C U hu b h
    rw [ite_eq_left h,ite_eq_left h']
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
