import FormalProof4FHE.LWE.GSWOneCircularHintProfileSecurity

/-! # Mean squared advantage over common translations of the full response -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CommonResponse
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

open RowShiftRank (phase)
open PairBalance (test)

/-! ## A common response translation of both original branches -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k

local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "adv" => advantage (native k) N pub (fresh k)

noncomputable def value (D : offer) (u : Bool) (w : Y) :=
  𝔼 s : Ks, score (testLaw s (0,if u then w + sig s else w)) D

noncomputable def gap (D : offer) (w : Y) := value k D true w - value k D false w

theorem origin (D : offer) : adv D = |gap k D 0| := by
  change |score realView D - score zeroView D| = _
  rw [ZeroResponse.source_eq,ZeroResponse.zero_eq,gap]
  simp only [value,ite_true,Bool.false_eq_true,ite_false,zero_add,
    PairBalance.offset_score,PairBalance.offset]
  rfl

theorem expansion (D : offer) (w : Y) :
    gap k D w = 𝔼 s, (phase k D s (w + sig s) - phase k D s w) := by
  simp only [gap,value,ite_true,Bool.false_eq_true,ite_false,RowShiftRank.real_phase,
    sub_sub_sub_cancel_right,Finset.expect_sub_distrib]

theorem average_zero (D : offer) : (𝔼 w, gap k D w) = 0 := by
  simp_rw [expansion]
  rw [Finset.expect_comm]
  suffices he : ∀ s, (𝔼 w, (phase k D s (w + sig s) - phase k D s w)) = 0 from by
    simp only [he,Finset.expect_const Finset.univ_nonempty]
  intro s
  rw [Finset.expect_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.expect_equiv (Equiv.addRight (sig s)) _ _ fun _ ↦ rfl)

end

/-! ## A universal estimate for both shifted branches -/

section

theorem jensen {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) :
    (𝔼 x, f x)^2 ≤ 𝔼 x, f x^2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J ↦ (1:ℝ)) f
  simpa only [one_mul,one_pow,Finset.expect_const Finset.univ_nonempty] using h

theorem diff_sq {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (a : G) :
    (𝔼 w, (f (w+a)-f w)^2) ≤ 4 * 𝔼 w, f w ^ 2 := by
  have h : (𝔼 w, f (w+a)^2) = 𝔼 w, f w^2 :=
    Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ ↦ rfl)
  calc
    _ ≤ 𝔼 w, (2*f (w+a)^2 + 2*f w^2) := by
      refine Finset.expect_le_expect fun w _ ↦ ?_
      nlinarith [sq_nonneg (f (w+a) + f w)]
    _ = _ := by
      rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect,h]
      ring

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)

theorem energy (D : offer) : (𝔼 w, gap k D w ^ 2) ≤ (1:ℝ) / 2^N := by
  simp_rw [expansion]
  calc
    _ ≤ 𝔼 w, 𝔼 s, (phase k D s (w + sig s) - phase k D s w)^2 :=
      Finset.expect_le_expect fun _ _ ↦ jensen _
    _ = 𝔼 s, 𝔼 w, (phase k D s (w + sig s) - phase k D s w)^2 := Finset.expect_comm _ _ _
    _ ≤ 𝔼 s, 4 * HintProfile.energyAt k D s :=
      Finset.expect_le_expect fun s _ ↦ diff_sq (phase k D s) (sig s)
    _ ≤ 4 * ((1/4:ℝ) / 2^N) := by
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (HintProfile.energy k D) (by norm_num)
    _ = _ := by ring

end

end

end FormalProof4FHE.LWE.GSWOneCircular.CommonResponse
