import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionStored

/-! # Rank bounds for injective encodings of uniform restrictions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCode
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open LeftoverHash (binarySubsetSum)
open NativeHints (deviation)
open NativeSpan (mixed_cauchy matrix_kernel applyRow mass)
variable {n : ℕ} {G X I : Type} [Fintype I] [Fintype X] [Fintype G] [AddCommGroup G]
local notation "Tmat" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "D" => (Fintype.card I : ℝ)

theorem encoded_energy {σ : I → Bits n} (hσ : Function.Injective σ)
    (J : (Tmat) → G → ℝ) (hj : ∀ T z, |J T z| ≤ 1) :
    ∑ i, (deviation (σ i) J)^2 ≤ K := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image σ))
    (f := fun s ↦ (deviation s J)^2) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image hσ.injOn] at h
  exact h.trans (NativeHints.energy J hj)

theorem encoded_rank [Nonempty I] {σ : I → Bits n} (hσ : Function.Injective σ)
    (F : X → I → ℝ) (hf : ∀ x i, |F x i| ≤ 1) (Y : (Tmat) → G → X) :
    (𝔼 i, |deviation (σ i) (fun T z ↦ F (Y T z) i)|)^2 ≤
      (Matrix.of F).rank * K / D := by
  obtain ⟨R,hr,he⟩ := matrix_kernel (Matrix.of F)
  let B := fun j i ↦ deviation (σ i) (fun T z ↦ F (Y T z) j)
  have hb (j) : ∑ i, (B j i)^2 ≤ K := encoded_energy hσ _ (fun T z ↦ hf _ _)
  have hm (i) : deviation (σ i) (fun T z ↦ F (Y T z) i) = ∑ j, B j i * R i j := by
    have ha (T z) : F (Y T z) i = ∑ j, F (Y T z) j * R i j := by
      exact (he (Y T z) i).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    simp only [deviation,B,ha,Finset.expect_sum_comm,← Finset.expect_mul,
      sub_mul,Finset.sum_sub_distrib]
  simp_rw [hm]
  refine (mixed_cauchy B (fun j i ↦ R i j)).trans ?_
  have ha : (𝔼 i, ∑ j, (B j i)^2) ≤ K := by
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),Finset.sum_comm]
    simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hb j))
  have hc : (𝔼 i, ∑ j, (R i j)^2) = (Matrix.of F).rank / D := by
    rw [Fintype.expect_eq_sum_div_card,← hr]
    rfl
  refine (mul_le_mul_of_nonneg_right ha (Finset.expect_nonneg
    fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
  rw [hc]
  ring

end

/-! ## A rank criterion for arbitrary mixtures of injective maps -/

section

open NativeProtocol (undo Efficient disclosed)
open NativeBias (correlated independentMean orbitBits)
open NativeHybrid (Accurate Certified error)
open StoredParity.Circuit
open LeftoverHash (binarySubsetSum)
variable (k : ℕ) {u d m t : ℕ} {I : Type} [Fintype I] [Nonempty I]
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "MapX" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Forms" => I → HelperEntropy.Observation k → Bits u → ℝ
local notation "glen" => NativeAux.bits k
local notation "sizeX" => (Fintype.card (Bits u) : ℝ)

theorem no_offset (Y : MapX) (F : Scores) (s : Ks) :
    correlated (NativeCube.lowBits k 0) (fun T z ↦ F (Y T z)) s -
      independentMean (fun T z ↦ F (Y T z)) s =
      deviation s (fun T z ↦ F (Y T z) s) := by
  have h (z : im) : NativeCube.lowBits k 0 z = 0 := by
    funext i
    simp [NativeCube.lowBits,Nat.mod_one]
  simp only [correlated,h,add_zero,Finset.expect_const Finset.univ_nonempty,
    independentMean,deviation]

variable {a : ℕ}
local notation "small" => (1/2:ℝ)^(k+a)

def Low (a : ℕ) (F : Obs → Bits u → ℝ) :=
  (∀ X x, |F X x| ≤ 1) ∧ (Matrix.of F).rank * 2^(glen + 2*(k+a)) ≤ 2^u

theorem low_error {F : Obs → Bits u → ℝ} (h : Low k a F) (Y : MapX)
    {σ : Bits u → Ks} (hσ : Function.Injective σ) :
    (𝔼 x, |deviation (σ x) (fun T z ↦ F (Y T z) x)|) ≤ small := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  refine (encoded_rank hσ F h.1 Y).trans ?_
  rw [image_card,Nat.cast_pow,Nat.cast_ofNat,show sizeX = (2:ℝ)^u by simp [Bits],
    ← pow_mul,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_assoc,← pow_add,mul_comm (k+a) 2]
  exact_mod_cast h.2

def Sandwich (a : ℕ) (σ : I → Bits u → Ks) (A : Scores) (δ : Obs → ℝ) :=
  ∃ B C : Forms, (∀ i, Low k a (B i)) ∧ (∀ i, Low k a (C i)) ∧
    (∀ i X x, B i X x ≤ A X (σ i x) ∧ A X (σ i x) ≤ C i X x) ∧
    (∀ X, (𝔼 i, 𝔼 x, (C i X x - B i X x)) ≤ δ X)

theorem sandwich_error {σ : I → Bits u → Ks} (hs : ∀ i, Function.Injective (σ i))
    (hu : NativeSlice.Uniform σ) {A : Scores} {δ : Obs → ℝ} (h : Sandwich k a σ A δ)
    (Y : MapX) :
    (𝔼 s, |deviation s (fun T z ↦ A (Y T z) s)|) ≤ small + small + 𝔼 T, 𝔼 z, δ (Y T z) := by
  obtain ⟨B,C,hB,hC,ha,hd⟩ := h
  rw [hu]
  have he (F : Forms) (hf : ∀ i, Low k a (F i)) :
      (𝔼 i, 𝔼 x, |deviation (σ i x) (fun T z ↦ F i (Y T z) x)|) ≤ small :=
    Finset.expect_le Finset.univ_nonempty fun i _ ↦ low_error k (hf i) Y (hs i)
  have ht : (𝔼 i, 𝔼 x, ((𝔼 T, 𝔼 z, C i (Y T z) x) - 𝔼 T, 𝔼 z, B i (Y T z) x)) ≤ 𝔼 T, 𝔼 z, δ (Y T z) := by
    simp only [← Finset.expect_sub_distrib]
    rw [NativeBias.swap_pairs]
    exact Finset.expect_le_expect fun T _ ↦
      Finset.expect_le_expect fun z _ ↦ hd (Y T z)
  refine le_trans ?_ (add_le_add (add_le_add (he B hB) (he C hC)) ht)
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ ↦ Finset.expect_le_expect fun x _ ↦ ?_
  exact NativeSlice.sandwich
    (Finset.expect_le_expect fun T _ ↦ (ha i (Y T _) x).1)
    (Finset.expect_le_expect fun T _ ↦ (ha i (Y T _) x).2)
    (Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun z _ ↦ (ha i (Y T z) x).1)
    (Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun z _ ↦ (ha i (Y T z) x).2)

end

/-! ## Adding the errors for transformations chosen after viewing the batch -/

section

open NativeProtocol (undo Efficient disclosed)
open NativeBias (correlated independentMean orbitBits)
open NativeHybrid (Accurate Certified error)
open StoredParity.Circuit
open LeftoverHash (binarySubsetSum)
variable (k : ℕ) {u d m t : ℕ} {I : Type} [Fintype I] [Nonempty I]
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "MapX" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
local notation "Half" => (1/2:ℝ)^k
variable {a : ℕ} {J : Type} [Fintype J]
local notation "small" => (1/2:ℝ)^(k+a)

def Pieces (A : Scores) (δ : ℝ) :=
  ∃ (a u : ℕ) (J I : Type) (_ : Fintype J) (_ : Fintype I) (_ : Nonempty I)
    (σ : J → I → Bits u → Ks) (F : J → Scores) (η : J → Obs → ℝ),
    Fintype.card J ≤ 2^a ∧ (∀ j i, Function.Injective (σ j i)) ∧
    (∀ j, NativeSlice.Uniform (σ j)) ∧ (∀ j, Sandwich k a (σ j) (F j) (η j)) ∧
    (∀ X s, A X s = ∑ j, F j X s) ∧ (∀ X, ∑ j, η j X ≤ δ)

theorem shrink (h : Fintype.card J ≤ 2^a) :
    (Fintype.card J:ℝ) * small ≤ Half := by
  have hc : (Fintype.card J:ℝ) ≤ 2^a := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_add,mul_left_comm,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,mul_one]

theorem sum_test (Y : MapX) (F : J → Scores) :
    (𝔼 s, |deviation s (fun T z ↦ ∑ j, F j (Y T z) s)|) ≤
      ∑ j, 𝔼 s, |deviation s (fun T z ↦ F j (Y T z) s)| := by
  simp only [deviation,Finset.expect_sum_comm,← Finset.sum_sub_distrib]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _

theorem comparison {A : Scores} {δ : ℝ} (h : Pieces k A δ) :
    Accurate k 0 A (Half + Half + δ) := by
  obtain ⟨a,u,J,I,hJ,hI,hne,σ,F,η,hc,hs,hu,hf,ha,hd⟩ := h
  intro Y
  unfold error
  simp_rw [no_offset,ha]
  refine (sum_test k Y F).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ sandwich_error k (hs j) (hu j) (hf j) Y)).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.expect_sum_comm]
  refine add_le_add (add_le_add (shrink k hc) (shrink k hc)) ?_
  exact Finset.expect_le Finset.univ_nonempty fun T _ ↦
    Finset.expect_le Finset.univ_nonempty fun z _ ↦ hd (Y T z)

theorem certified (hh : NativeCube.Enough k 0) {E : Observers} {δ : ℝ}
    (h : Pieces k (orbitBits k E) δ) :
    Certified k E (Half + Half + δ) :=
  ⟨0,hh,comparison k h⟩

theorem enough_zero : ∀ᶠ i in atTop, NativeCube.Enough i 0 := by
  filter_upwards [NativeCube.fixed_degree 0] with i hi
  exact le_trans (by decide : 2^0+1 ≤ (2:ℕ)^(0+1)+1) (NativeCube.fits_offset i _ hi)

theorem sum_original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Pieces i (orbitBits i (undo i (D i))) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply NativeHybrid.original_secure hl P D hd (fun i ↦ (1/2:ℝ)^i + (1/2:ℝ)^i + δ i)
    (negligible_ofReal_add (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible) hδ)
  filter_upwards [h,enough_zero] with i hi h0
  exact certified i h0 hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCode
