import FormalProof4FHE.LWE.GSWOneCircularCommonResponseSecurity

/-! # Sparse exceptional shifts for the complete fresh GSW key -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseSpread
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
open CommonResponse (gap)

/-! ## Signed weights on the common response translations -/

section

theorem arithmetic {n k : ℕ} (h : 2*k ≤ n) :
    (2:ℝ)^(n-2*k) * (1/2^n) = ((1/2:ℝ)^k)^2 := by
  rw [mul_one_div,div_pow,one_pow,div_pow,one_pow,one_div,← pow_mul,
    mul_comm k 2,div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff (by positivity),
    ← pow_add,Nat.sub_add_cancel h]

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k
local notation "offer" => ViewObserver k

local notation "Y" => Affine.Body k

noncomputable def weighted (D : offer) (p : Y → ℝ) := 𝔼 w, p w * |gap k D w|

theorem square (D : offer) (p : Y → ℝ) :
    weighted k D p ^ 2 ≤ (𝔼 w, p w ^ 2) * (1/2^N) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ p (fun w ↦ |gap k D w|)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (CommonResponse.energy k D)
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))

theorem small (D : offer) (h : 2*k ≤ N) (p : Y → ℝ)
    (hp : (𝔼 w, p w ^ 2) ≤ (2:ℝ)^(N-2*k)) : weighted k D p ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← arithmetic h]
  exact (square k D p).trans (mul_le_mul_of_nonneg_right hp (by positivity))

end

end

/-! ## Conditioning on any sufficiently large set of translations -/

section

variable {J : Type} [Fintype J] [Nonempty J]

noncomputable def density (T : Finset J) (j : J) :=
  if j ∈ T then (Fintype.card J : ℝ) / T.card else 0

theorem integrate (T : Finset J) (f : J → ℝ) :
    (𝔼 j, density T j * f j) = 𝔼 j ∈ T, f j := by
  simp only [density,ite_mul,zero_mul,Finset.expect_eq_sum_div_card,Finset.card_univ,
    Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]
  rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

theorem norm (T : Finset J) (ht : T.Nonempty) :
    (𝔼 j, density T j^2) = (Fintype.card J : ℝ) / T.card := by
  simp_rw [sq]
  rw [integrate]
  refine (Finset.expect_congr rfl fun j hj ↦ ?_).trans (Finset.expect_const ht _)
  exact ite_eq_left hj

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k
local notation "offer" => ViewObserver k

local notation "Y" => Affine.Body k

theorem nonempty (T : Finset Y) (hd : Fintype.card Y ≤ 2^(N-2*k) * T.card) : T.Nonempty := by
  refine Finset.card_pos.mp <| Nat.pos_of_ne_zero fun e ↦ ?_
  rw [e,mul_zero] at hd
  exact (not_le.mpr (Fintype.card_pos (α := Y))) hd

theorem mean (D : offer) (h : 2*k ≤ N) (T : Finset Y)
    (hd : Fintype.card Y ≤ 2^(N-2*k) * T.card) :
    (𝔼 w ∈ T, |gap k D w|) ≤ Half := by
  have ht := Finset.card_pos.mpr (nonempty k T hd)
  rw [← integrate]
  apply small k D h
  rw [norm T (Finset.card_pos.mp ht),div_le_iff₀ (by positivity)]
  exact_mod_cast hd

theorem large (D : offer) (h : 2*k ≤ N) (T : Finset Y)
    (hd : Fintype.card Y ≤ 2^(N-2*k) * T.card)
    (u : Y) (δ : ℝ) (he : ∀ w ∈ T, |gap k D u| ≤ δ + |gap k D w|) :
    |gap k D u| ≤ δ + Half := by
  have ht := nonempty k T hd
  have hc := Finset.expect_le_expect (s := T) (f := fun _ ↦ |gap k D u|)
    (g := fun w ↦ δ + |gap k D w|) he
  rw [Finset.expect_const ht,Finset.expect_add_distrib,Finset.expect_const ht] at hc
  exact hc.trans (add_le_add_right (mean k D h T hd) _)

theorem rare (D : offer) (h : 2*k ≤ N) (T : Finset Y) (ht : ∀ w ∈ T, Half < |gap k D w|) :
    2^(N-2*k) * T.card < Fintype.card Y := by
  by_contra! hd
  have hc : (𝔼 _w ∈ T, Half) < 𝔼 w ∈ T, |gap k D w| := by
    rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card]
    have hpos := Finset.card_pos.mpr (nonempty k T hd)
    exact div_lt_div_of_pos_right
      (Finset.sum_lt_sum_of_nonempty (nonempty k T hd) ht) (by positivity)
  rw [Finset.expect_const (nonempty k T hd)] at hc
  exact (not_lt.mpr (mean k D h T hd)) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseSpread
