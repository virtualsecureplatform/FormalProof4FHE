import FormalProof4FHE.LWE.GSWOneCircularPairedBitsBound

/-! # The cost of approximating the binary comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedBits

open GSWSelfKey Prediction GSWSampling Security
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open PairedAverage (linked baseline Light Controlled controlled)

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Profile" => Bits n → (Fin n → G) → G → ℝ
local notation "B" => ZMod 2
local notation "Q" => Fin n → ZMod 2
local notation "BitTest" => Bits n → (Fin n → ZMod 2) → ZMod 2 → ℝ
local notation "half" k:arg => (1 / 2 : ℝ)^k

/-! ## A separate sign for each secret -/

open PairedAverage (charge change center variation controlled_of_light)
open NativeHints (deviation)
open BoundedMoment (expectation_const_mul)

/-- Mean absolute discrepancy, taken before averaging over the secret. -/
noncomputable def conditional (J : Profile) := 𝔼 s, |deviation s (J s)|

noncomputable def twist (σ : K → ℝ) (J : Profile) : Profile :=
  fun s X u ↦ J s X u * σ s

theorem light_twist {k : ℕ} {J : Profile} (h : Light k J)
    (σ : K → ℝ) (hσ : ∀ s, |σ s| = 1) : Light k (twist σ J) := by
  have he : change (twist σ J) = change J * Matrix.diagonal σ := by
    ext t s
    rw [Matrix.mul_diagonal]
    simp only [change,of_apply,deviation,twist,← Finset.expect_mul,sub_mul]
  have ha (s : K) : (σ s)^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have hv : variation (twist σ J) = variation J := by
    simp only [variation,center,twist,← Finset.expect_mul,← sub_mul,mul_pow,ha,mul_one]
  unfold Light charge at *
  rw [hv,he]
  have hp : 0 ≤ variation J := by
    exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  exact le_trans (by gcongr; exact Matrix.rank_mul_le_left _ _) h

theorem controlled_twist {k : ℕ} {J : Profile} (h : Controlled k J)
    (σ : K → ℝ) (hσ : ∀ s, |σ s| = 1) : Controlled k (twist σ J) := by
  obtain ⟨I,inst,μ,F,hf,he⟩ := h
  refine ⟨I,inst,μ,fun i ↦ twist σ (F i),fun i ↦ light_twist (hf i) σ hσ,?_⟩
  intro s T w
  simp only [twist,he,mul_comm _ (σ s),expectation_const_mul]

theorem conditional_bound {k : ℕ} {J : Profile} (h : Controlled k J) :
    conditional J ≤ half k := by
  let σ := fun s ↦ if 0 ≤ deviation s (J s) then (1:ℝ) else -1
  have hσ (s : K) : |σ s| = 1 := by unfold σ; split <;> simp
  have he : conditional J = linked (twist σ J) - baseline (twist σ J) := by
    rw [conditional,linked,baseline,← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    simp only [twist,← Finset.expect_mul,← sub_mul]
    change |deviation s (J s)| = deviation s (J s) * σ s
    unfold σ
    split
    · next hp => rw [abs_of_nonneg hp,mul_one]
    · next hp => rw [abs_of_neg (lt_of_not_ge hp),mul_neg_one]
  rw [he]
  exact (le_abs_self _).trans (controlled (controlled_twist h σ hσ))

/-! ## The error of ignoring the parity bit -/

/-- Discard the parity bit and retain just the starts of all stages. -/
noncomputable def plain (J : Profile) (L : ℕ) : BitTest :=
  fun s _ _ ↦ ∑ i ∈ Finset.range L, stage J i s

theorem plain_controlled (k : ℕ) (J : Profile) (L : ℕ) : Controlled k (plain J L) := by
  apply controlled_of_light
  simp only [Light,charge,variation,center,plain,Finset.expect_const Finset.univ_nonempty,
    sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
  positivity

theorem total_eq (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0)
    (s : K) (x : Q) (b : B) :
    total J L s x b - plain J L s x b =
      if b = binarySubsetSum x s then deviation s (J s) else 0 := by
  by_cases hb : b = binarySubsetSum x s
  · simp only [total,plain,digit_eq,ite_eq_left hb,← Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub (fun i ↦ stage J i s),finish J L hL,start]
    rfl
  simp only [total,plain,digit_eq,ite_eq_right hb,sub_self]

theorem plain_error (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0) :
    error (total J L) (plain J L) = conditional J / 2 := by
  simp only [error,total_eq J L hL,apply_ite abs,abs_zero,pair,add_zero,
    Finset.expect_const Finset.univ_nonempty,← Finset.expect_div,conditional]

theorem conditional_total (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0) :
    conditional (total J L) = conditional J / 2 := by
  rw [conditional,conditional,Finset.expect_div]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have h (x : Q) (b : B) : total J L s x b =
      (if b = binarySubsetSum x s then deviation s (J s) else 0) + plain J L s x b :=
    sub_eq_iff_eq_add.mp (total_eq J L hL s x b)
  unfold deviation
  simp only [h,plain,ite_true,Finset.expect_add_distrib,pair,add_zero,
    Finset.expect_const Finset.univ_nonempty,add_sub_add_right_eq_sub]
  rw [show ∀ a : ℝ, a-a/2 = a/2 by intro a; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rfl

theorem conditional_stable (F R : BitTest) :
    conditional F ≤ error F R + conditional R := by
  simp only [conditional,error,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have ha := abs_sub_le (deviation s (F s)) (deviation s (R s)) 0
  simp only [sub_zero] at ha
  refine ha.trans (add_le_add ?_ le_rfl)
  simp only [deviation,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  rw [sub_sub_sub_comm,← Finset.expect_sub_distrib]
  exact binary _ (fun b ↦ F s x b - R s x b)

theorem converse {k : ℕ} (J : Profile) (L : ℕ) (hL : ∀ w : G, (2^L : ℕ) • w = 0)
    (R : BitTest) (hr : Controlled k R) :
    conditional J / 2 ≤ error (total J L) R + half k := by
  rw [← conditional_total J L hL]
  exact (conditional_stable _ _).trans (add_le_add le_rfl (conditional_bound hr))

end FormalProof4FHE.LWE.GSWOneCircular.PairedBits
