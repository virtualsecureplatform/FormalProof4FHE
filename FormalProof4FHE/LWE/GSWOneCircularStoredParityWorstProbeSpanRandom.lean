import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanPacked

/-! # A uniform bound for the compressed test -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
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

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k
variable {t m : ℕ} (X : Fin t → Prediction.Bits r) (C : Fin m → Prediction.Bits t)

theorem count_packed (A : Fin m → Secret k) :
    (𝔼 b : L, if member A (known k e b) then (1:ℝ) else 0) ≤
      (2:ℝ)^m / 2^(N-D) := by
  let U := Finset.univ.filter (fun b ↦ member A (known k e b) = true)
  have hs : U.image (known k e) ⊆ Finset.univ.image (encode A) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    have hh : member A (known k e b) = true := (Finset.mem_filter.mp hb).2
    simp only [member,decide_eq_true_eq] at hh
    obtain ⟨c,hc⟩ := hh
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hc⟩
  have h := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (known_injective k e),
    Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hl : Fintype.card (L) = 2^(N-D) := by
    unfold Prediction.Bits
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [hl,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem random_eq :
    idealRate k (probeTest k e p f X C) =
      𝔼 Y : Batch k, 𝔼 b : L, detected (response k e p f (save Y) (origin (N-D)))
        (known k e b) X C := by
  unfold idealRate
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro b _
  let τ : Equiv.Perm (Batch k) :=
    Equiv.prodCongr (Equiv.addRight (offset k e p b)) (Equiv.refl _)
  refine Fintype.expect_equiv τ _ _ ?_
  intro Y
  unfold probeTest detected
  rw [same_list k e p f Y b]
  rfl

theorem packed_small (hm : m + k ≤ N-D) :
    idealRate k (probeTest k e p f X C) ≤ (1/2:ℝ)^k := by
  rw [random_eq,← Finset.expect_const (Finset.univ_nonempty (α := Batch k)) ((1/2:ℝ)^k)]
  refine Finset.expect_le_expect fun Y _ ↦ (count_packed k e
    (packed (response k e p f (save Y) (origin (N-D))) X C)).trans ?_
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
