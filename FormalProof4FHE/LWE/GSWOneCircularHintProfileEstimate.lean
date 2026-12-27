import FormalProof4FHE.LWE.GSWOneCircularRowShiftRankSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeAuxSecurity

/-! # Phase-profile estimates under an arbitrary hint -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintProfile
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank difference)
open NativeHints (observeBody)
open RowShiftRank (phase)
open NativeAux (decision compressedView)

/-! ## Selecting a conditional phase profile with an arbitrary hint -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k

local notation "F" => Bits (dimension k) → ViewObserver k

noncomputable def rankAt (D : offer) (s : Ks) : ℝ := (translates (phase k D s)).rank

noncomputable def energyAt (D : offer) (s : Ks) := 𝔼 w, phase k D s w ^ 2

theorem rank_nonneg (D : offer) (s : Ks) : 0 ≤ rankAt k D s := Nat.cast_nonneg _

theorem energy_nonneg (D : offer) (s : Ks) : 0 ≤ energyAt k D s :=
  Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem energy (D : offer) : (𝔼 s, energyAt k D s) ≤ (1/4:ℝ) / 2^N := by
  have hh := RowAverages.square_mean (RowShiftRank.read k D) (fun _ ↦ Noise) (RowShiftRank.unit k D)
  rw [Fintype.card_fin] at hh
  exact hh

theorem select {X J : Type} [Fintype X] [Fintype J] (a : X → J) (h : J → X → ℝ)
    (hn : ∀ j x, 0 ≤ h j x) {R : ℝ} (hb : ∀ j, (𝔼 x, h j x) ≤ R) :
    (𝔼 x, h (a x) x) ≤ Fintype.card J * R := by
  refine le_trans (b := 𝔼 x, ∑ j, h j x) (Finset.expect_le_expect fun x _ ↦
    Finset.single_le_sum (f := fun j ↦ h j x) (fun j _ ↦ hn j x) (Finset.mem_univ _)) ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦ hb j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

noncomputable def selectedRank (D : F) := 𝔼 s, rankAt k (D s) s

theorem selected_nonneg (D : F) : 0 ≤ selectedRank k D :=
  Finset.expect_nonneg fun _ _ ↦ rank_nonneg k _ _

end

/-! ## Independent acceptance bounds for every output of a hint -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "Y" => Affine.Body k

variable {J : Type} [Fintype J]
local notation "C" => (Fintype.card J : ℝ)

theorem selected (a : Ks → J) (d : J → offer) (w : Ks → Y) :
    (𝔼 s, |phase k (d (a s)) s (w s)|)^2 ≤
      selectedRank k (d ∘ a) * (C * ((1/4:ℝ) / 2^N)) := by
  have he := select a (fun j ↦ energyAt k (d j))
    (fun j ↦ energy_nonneg k (d j)) (fun j ↦ energy k (d j))
  exact (RowShiftRank.absolute (fun s ↦ phase k (d (a s)) s) w).trans
    (mul_le_mul_of_nonneg_left he (selected_nonneg k _))

theorem pair (a : Ks → J) (d : J → offer) (u v : Ks → Y) :
    (𝔼 s, |phase k (d (a s)) s (u s) - phase k (d (a s)) s (v s)|)^2 ≤
      C * selectedRank k (d ∘ a) / 2^N := by
  let B := fun w : Ks → Y ↦ 𝔼 s, |phase k (d (a s)) s (w s)|
  let R := selectedRank k (d ∘ a)
  have he (w) : B w ^ 2 ≤ R * (C * ((1/4:ℝ) / 2^N)) := selected k a d w
  have hu : (𝔼 s, |phase k (d (a s)) s (u s) - phase k (d (a s)) s (v s)|) ≤ B u + B v := by
    unfold B
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ ↦ abs_sub _ _
  refine (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) hu 2).trans ?_
  change _ ≤ C * R / 2^N
  rw [show C * R / 2^N = 4 * (R * (C * ((1/4:ℝ) / 2^N))) by ring]
  linarith [sq_nonneg (B u-B v),he u,he v]

theorem messages (a : Ks → J) (d : J → offer) (v : Ks → Ks) :
    (𝔼 s, difference k (d (a s)) s (v s))^2 ≤ C * selectedRank k (d ∘ a) / 2^N := by
  unfold difference
  simp_rw [NativeHints.observe_body]
  simpa only [RowShiftRank.real_phase,sub_sub_sub_cancel_right,observeBody] using
    pair k a d (fun s ↦ Worst.PublicRelation.Lifted.gadgetBlock k *ᵥ
      Worst.PublicRelation.Lifted.message k (v s) s)
      (fun s ↦ Worst.PublicRelation.Lifted.gadgetBlock k *ᵥ
        Worst.PublicRelation.Lifted.message k (blank k) s)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintProfile
