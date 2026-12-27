import FormalProof4FHE.LWE.GSWOneCircularSimultaneousKeysModel

/-! # Coupling the native projection to a second uniform secret -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OppositePlant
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

/-! ## Uniform pairs with one opposite bit -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "X" => Bits n
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)

theorem nonempty (s : X) (p : Fin n) : (opposite s p).Nonempty :=
  Finset.card_pos.mp (by rw [halves]; positivity)

theorem exchange (p : Fin n) (F : X → X → ℝ) :
    (𝔼 s, 𝔼 t ∈ opposite s p, F s t) = 𝔼 t, 𝔼 s ∈ opposite t p, F s t := by
  simp only [Finset.expect_eq_sum_div_card,halves,← Finset.sum_div]
  congr 2
  simp only [ProjectionFibers.opposite,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [ne_comm]

theorem flip (s t : X) (F : (Rows) → ℝ) :
    (𝔼 C, F (force C s t)) = 𝔼 C, F (force C t s) := by
  by_cases h : s = t
  · rw [h]
  rw [← HelperEntropy.force_mean _ _ h,← HelperEntropy.force_mean _ _ (Ne.symm h)]
  simp only [eq_comm]

theorem energy {L : Type} [Fintype L] (s : X) (p : Fin n) (a : X → L)
    (F : L → (Rows) → ℝ) (h : ∀ z C, |F z C| ≤ 1) :
    (𝔼 t ∈ opposite s p, (PlantedMasks.delta s t (F (a t)))^2) ≤
      Fintype.card L * K / (2:ℝ)^(n-1) := by
  rw [Finset.expect_eq_sum_div_card,halves,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ t, ∑ z, (PlantedMasks.delta s t (F z))^2) ?_ ?_
  · refine le_trans (b := ∑ t, (PlantedMasks.delta s t (F (a t)))^2)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)) ?_
    exact Finset.sum_le_sum fun t _ ↦ Finset.single_le_sum
      (f := fun z ↦ (PlantedMasks.delta s t (F z))^2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (a t))
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun z _ ↦ PlantedMasks.total_energy s (F z) (h z))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem menu {L : Type} [Fintype L] (s : X) (p : Fin n) (a : X → L)
    (F : L → (Rows) → ℝ) (h : ∀ z C, |F z C| ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (hc : Fintype.card L * K / (2:ℝ)^(n-1) ≤ ε^2) :
    (𝔼 t ∈ opposite s p, |(𝔼 C, F (a t) (force C s t)) - 𝔼 C, F (a t) C|) ≤ ε := by
  apply le_of_sq_le_sq _ he
  refine (HelperEntropy.square_mean (nonempty s p) _).trans ?_
  simp only [sq_abs]
  exact (energy s p a F h).trans hc

end

/-! ## A forced projection seen through a short label of the other secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => HelperEntropy.Image k
local notation "bits" => NativeAux.bits k
local notation "Half" => (1/2:ℝ)^k
local notation "Pmat" => HelperEntropy.Projection k

local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "opp" => ProjectionFibers.opposite

def plant (s t : Ks) (C : Pmat) : Pmat := Matrix.of (force (Matrix.of.symm C) s t)

theorem planted (s t : Ks) (C : Pmat) :
    binaryEmbed t ᵥ* plant k s t C = binaryEmbed s ᵥ* plant k s t C := by
  unfold plant
  simpa only [HelperEntropy.subset_eq] using
    (HelperEntropy.force_equal (Matrix.of.symm C) s t).symm

theorem flip_plant (s t : Ks) (F : Pmat → ℝ) :
    (𝔼 C, F (plant k s t C)) = 𝔼 C, F (plant k t s C) := by
  refine (Fintype.expect_equiv Matrix.of.symm _ _ fun _ ↦ rfl).trans ?_
  exact (flip s t (fun A : Rows ↦ F (Matrix.of A))).trans
    (Fintype.expect_equiv Matrix.of _ _ (by intro A; simp [plant]))

def Room (i : ℕ) := NativeAux.bits i + (2*i+1) ≤ dimension i

def allowance (i : ℕ) := dimension i - (NativeAux.bits i + (2*i+1))

theorem room : ∀ᶠ i in atTop, Room i := by
  filter_upwards [HelperEntropy.half_space] with i hi
  unfold Room NativeAux.bits
  rw [dim_formula i]
  omega

theorem full_rate (a : ℕ) : ∀ᶠ i in atTop,
    a * (dimension i - allowance i) ≤ dimension i := by
  filter_upwards [HelperEntropy.projection_space a] with i hi
  have hh : dimension i - allowance i ≤ NativeAux.bits i+(2*i+1) := by unfold allowance; omega
  refine (Nat.mul_le_mul_left a hh).trans ?_
  exact hi.trans (by rw [dim_formula i]; omega)

theorem measure (hr : Room k) (u : ℕ) (hu : u ≤ 2^allowance k) :
    (u:ℝ) * Fintype.card (im) / 2^(N-1) ≤ Half^2 := by
  have hs : (u:ℝ) ≤ (2:ℝ)^allowance k := by exact_mod_cast hu
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by positivity)) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold allowance
  unfold Room at hr
  omega

theorem selected (hr : Room k) {L : Type} [Fintype L] (hc : Fintype.card L ≤ 2^allowance k)
    (s : Ks) (p : Fin N) (a : Ks → L) (F : L → Pmat → ℝ) (h : ∀ z C, |F z C| ≤ 1) :
    (𝔼 t ∈ opp s p, |(𝔼 C, F (a t) (plant k s t C)) - 𝔼 C, F (a t) C|) ≤ Half := by
  refine le_trans ?_ (menu s p a (fun z (A : Fin N → im) ↦ F z (Matrix.of A))
    (fun z C ↦ h z _) (by positivity) (measure k hr _ hc))
  apply Finset.expect_le_expect
  intro t _
  refine le_of_eq ?_
  rfl

theorem hide (hr : Room k) (s : Ks) (p : Fin N)
    (F : Pmat → ℝ) (h : ∀ C, |F C| ≤ 1) :
    |(𝔼 t ∈ opp s p, 𝔼 C, F (plant k s t C)) - 𝔼 C, F C| ≤ Half := by
  have he := selected k hr (L := Unit) (by simp; exact Nat.one_le_pow _ _ (by decide))
    s p (fun _ ↦ ()) (fun _ ↦ F) (fun _ ↦ h)
  have hh : (𝔼 t ∈ opp s p, ((𝔼 C, F (plant k s t C)) - 𝔼 C, F C)) =
      (𝔼 t ∈ opp s p, 𝔼 C, F (plant k s t C)) - 𝔼 C, F C := by
    rw [Finset.expect_sub_distrib,Finset.expect_const (nonempty s p)]
  rw [← hh]
  exact (Finset.abs_expect_le _ _).trans he

theorem hide_flip (hr : Room k) (t : Ks) (p : Fin N)
    (F : Pmat → ℝ) (h : ∀ C, |F C| ≤ 1) :
    |(𝔼 s ∈ opp t p, 𝔼 C, F (plant k s t C)) - 𝔼 C, F C| ≤ Half := by
  simp_rw [fun s ↦ flip_plant k s t F]
  exact hide k hr t p F h

end

end FormalProof4FHE.LWE.GSWOneCircular.OppositePlant
