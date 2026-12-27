import FormalProof4FHE.LWE.GSWOneCircularZeroResponseSecurity

/-! # Resampling inside arbitrary classes before planting a projection -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberPlant
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open ProjectionFibers (opposite halves)
open HelperEntropy (force)
open SimultaneousKeys (seeds generate joint actual shift)
open OppositePlant (plant planted)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open HelperEntropy (resample resample_first resample_square resample_le has_point)

/-! ## Symmetric resampling for an arbitrary partition of the key space -/

section

variable {α L : Type} [Fintype α] (a : α → L)
local notation "cell" => HelperEntropy.fiber a

theorem swap (F : α → α → ℝ) :
    resample a F = resample a (fun y x ↦ F x y) := by
  simp only [resample,Finset.expect_eq_sum_div_card,Finset.sum_div]
  simp only [HelperEntropy.fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : a x = a y
  · rw [h]
  simp [h,Ne.symm h]

theorem second (F : α → ℝ) :
    resample a (fun _ y ↦ F y) = 𝔼 y, F y := by
  rw [swap,resample_first]

theorem abs_gap (F G : α → α → ℝ) :
    |resample a F - resample a G| ≤ resample a (fun x y ↦ |F x y - G x y|) := by
  unfold resample
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem sum_bound [Fintype L] (b : ℝ) (hb : 0 ≤ b) (F : α → α → ℝ)
    (h : ∀ x, (∑ y ∈ cell (a x), F x y) ≤ b) :
    resample a F ≤ Fintype.card L * b / Fintype.card α := by
  unfold resample
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_fiberwise Finset.univ a]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hh (z : L) :
      (∑ x ∈ cell z, 𝔼 y ∈ cell (a x), F x y) ≤ b := by
    by_cases hn : (cell z).Nonempty
    · refine le_trans (b := ∑ _ ∈ cell z, b / (cell z).card)
        (Finset.sum_le_sum fun x hx ↦ ?_) ?_
      · rw [Finset.expect_eq_sum_div_card]
        refine (div_le_div_of_nonneg_right (h x) (Nat.cast_nonneg _)).trans_eq ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hn.card_pos.ne')]
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    exact hb
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using!
    (Finset.sum_le_sum (s := Finset.univ) (fun z _ ↦ hh z))

end

/-! ## The cost of forcing equal projections inside arbitrary classes -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Pmat" => HelperEntropy.Projection k

local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "K" => (Fintype.card (HelperEntropy.Image k) : ℝ)

theorem energy {J : Type} [Fintype J] (s : Ks) (U : Finset (Ks)) (τ : Equiv.Perm (Ks))
    (a : Ks → J) (F : J → Pmat → ℝ) (h : ∀ j C, |F j C| ≤ 1) :
    (∑ y ∈ U, ((𝔼 C, F (a y) (plant k s (τ y) C)) - 𝔼 C, F (a y) C)^2) ≤
      Fintype.card J * K := by
  let f := fun j (A : Rows) ↦ F j (Matrix.of A)
  change (∑ y ∈ U, (PlantedMasks.delta s (τ y) (f (a y)))^2) ≤ _
  refine le_trans (b := ∑ y, ∑ j, (PlantedMasks.delta s (τ y) (f j))^2) ?_ ?_
  · refine le_trans (b := ∑ y, (PlantedMasks.delta s (τ y) (f (a y)))^2)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)) ?_
    exact Finset.sum_le_sum fun y _ ↦ Finset.single_le_sum
      (f := fun j ↦ (PlantedMasks.delta s (τ y) (f j))^2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (a y))
  rw [Finset.sum_comm]
  have hh (j : J) : (∑ y, (PlantedMasks.delta s (τ y) (f j))^2) ≤ K := by
    rw [Equiv.sum_comp τ (fun t ↦ (PlantedMasks.delta s t (f j))^2)]
    exact PlantedMasks.total_energy s (f j) fun C ↦ h j _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hh j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem cost (hr : Bound) (l j : ℕ) (hc : l*j ≤ 2^Cap) :
    (l:ℝ) * ((j:ℝ) * K) / Fintype.card (Ks) ≤ Half^2 := by
  have ht : Fintype.card (Ks) = 2^N := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← mul_assoc,← Nat.cast_mul,ht,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (OppositePlant.measure k hr _ hc)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

theorem plant_bound {L J : Type} [Fintype L] [Fintype J] (hr : Bound)
    (hc : Fintype.card L * Fintype.card J ≤ 2^Cap)
    (a : Ks → L) (σ : Ks → Ks) (τ : Equiv.Perm (Ks)) (tag : Ks → Ks → J)
    (F : Ks → J → Pmat → ℝ) (h : ∀ x j C, |F x j C| ≤ 1) :
    resample a (fun x y ↦ |(𝔼 C, F x (tag x y) (plant k (σ x) (τ y) C)) -
      𝔼 C, F x (tag x y) C|) ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (resample_square a _).trans ?_
  simp only [sq_abs]
  exact (sum_bound a _ (by positivity) _
    (fun x ↦ energy k (σ x) _ τ (tag x) (F x) (h x))).trans (cost k hr _ _ hc)

theorem hide {L : Type} [Fintype L] (hr : Bound)
    (hc : Fintype.card L ≤ 2^Cap)
    (a : Ks → L) (σ : Ks → Ks) (τ : Equiv.Perm (Ks))
    (F : Ks → Pmat → ℝ) (h : ∀ x C, |F x C| ≤ 1) :
    |resample a (fun x y ↦ 𝔼 C, F x (plant k (σ x) (τ y) C)) -
      𝔼 x, 𝔼 C, F x C| ≤ Half := by
  rw [← resample_first a (fun x ↦ 𝔼 C, F x C)]
  exact (abs_gap _ _ _).trans (plant_bound k (J := Unit) hr (by simpa using hc)
    a σ τ (fun _ _ ↦ ()) (fun x _ ↦ F x) (fun x _ ↦ h x))

theorem reverse {L : Type} [Fintype L] (hr : Bound)
    (hc : Fintype.card L ≤ 2^Cap)
    (a : Ks → L) (τ : Equiv.Perm (Ks))
    (F : Ks → Pmat → ℝ) (h : ∀ t C, |F t C| ≤ 1) :
    |resample a (fun x y ↦ 𝔼 C, F (τ y) (plant k x (τ y) C)) -
      𝔼 t, 𝔼 C, F t C| ≤ Half := by
  rw [swap,← Fintype.expect_equiv τ (fun y ↦ 𝔼 C, F (τ y) C) (fun t ↦ 𝔼 C, F t C)
    (by intro y; rfl)]
  simp_rw [fun x y ↦ OppositePlant.flip_plant k x (τ y) (F (τ y))]
  exact hide k hr hc a τ (Equiv.refl _) (fun y ↦ F (τ y)) (fun y ↦ h (τ y))

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberPlant
