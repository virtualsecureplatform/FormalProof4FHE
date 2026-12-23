import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileParity

/-! # Moment bound for a block of hidden bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect)

section Moments

variable {Y : Type} [Fintype Y] {n : ℕ} (p : ProbComp Y)
    (z : Fin n → Y → ℝ) (hz : ∀ i x, z i x * z i x = 1) (S : Finset (Fin n))
local notation "I" => Fin n

def toggleSet (j : I) := if j ∈ S then S.erase j else insert j S

def monomial (x : Y) := ∏ i ∈ S, z i x

omit [Fintype Y] in
include hz in
theorem toggle_mul (j : I) (x : Y) :
    z j x * monomial z S x = monomial z (toggleSet S j) x := by
  unfold monomial toggleSet
  by_cases h : j ∈ S
  · rw [ite_eq_left h,← Finset.mul_prod_erase _ _ h,← mul_assoc,hz,one_mul]
  rw [ite_eq_right h,Finset.prod_insert h]

def margin (x : Y) := ∑ j, z j x

noncomputable def moment (l : ℕ) := expectation p (fun x ↦ margin z x ^ l * monomial z S x)

include hz in
theorem moment_succ (l : ℕ) :
    moment p z S (l+1) = ∑ j, moment p z (toggleSet S j) l := by
  unfold moment
  rw [← sum_expect p (fun x j ↦ margin z x ^ l * monomial z (toggleSet S j) x)]
  apply congrArg (expectation _)
  funext x
  rw [pow_succ]
  simp only [margin,Finset.mul_sum,Finset.sum_mul,mul_assoc,toggle_mul z hz]

theorem card_toggle (j : I) :
    (if j ∈ S then (toggleSet S j).card + 1 = S.card
      else (toggleSet S j).card = S.card + 1) := by
  unfold toggleSet
  split
  next h => exact Finset.card_erase_add_one h
  next h => exact Finset.card_insert_of_notMem h

theorem toggle_sum (D' : ℕ) (hd : S.card ≤ D') (L : ℝ) (hl' : 1 ≤ L)
    (he : (n:ℝ) = L^2) :
    (∑ j : I, if j ∈ S then L else 1/L) ≤ (D'+1:ℝ) * L := by
  have ht (j : I) : (if j ∈ S then L else 1/L) ≤ (if j ∈ S then L else 0) + 1/L := by
    split <;> linarith [show 0 ≤ 1/L by positivity]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ ht j)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,he,show L^2*(1/L) = L by field_simp,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)) le_rfl

theorem toggle_ratio (j : I) (L : ℝ) (hl' : 1 ≤ L) :
    L^S.card = L^(toggleSet S j).card * (if j ∈ S then L else 1/L) := by
  have he := card_toggle S j
  split at he
  next h => rw [ite_eq_left h,← he,pow_succ]
  next h => rw [ite_eq_right h,he,pow_succ]; field_simp


variable {ε : ℝ} (hp : 0 ≤ ε)
    (hb : ∀ A : Finset (Fin n), A.Nonempty → |expectation p (monomial z A)| ≤ ε)

include hz hp in
theorem bounded_moment (d : ℕ)
    (hb' : ∀ A : Finset (Fin n), A.Nonempty → A.card ≤ d → |expectation p (monomial z A)| ≤ ε) (L : ℝ) (hl' : 1 ≤ L)
    (he : (n:ℝ) = L^2) (l : ℕ) (hd : S.card+l ≤ d) :
    |moment p z S l| * L^S.card ≤
      (((d:ℝ)+1)*L)^l + (n:ℝ)^l * ε * L^S.card := by
  induction l generalizing S with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    by_cases h : S.Nonempty
    · have hu := mul_le_mul_of_nonneg_right (hb' S h (by omega))
        (by positivity : 0 ≤ L^S.card)
      simp only [moment,pow_zero,one_mul]
      exact hu.trans (le_add_of_nonneg_left zero_le_one)
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [moment,monomial,expectation_const,hp]
  | succ l ih =>
    let g := fun j : I ↦ if j ∈ S then L else 1/L
    let c := (((d:ℝ)+1)*L)^l
    let t := (n:ℝ)^l * ε * L^S.card
    have hu (j : I) : |moment p z (toggleSet S j) l| * L^S.card ≤ c * g j + t := by
      have hx := card_toggle S j
      have hg : 0 ≤ g j := by unfold g; split <;> positivity
      have ht := mul_le_mul_of_nonneg_right (ih (toggleSet S j) (by split at hx <;> omega)) hg
      rw [add_mul,mul_assoc _ (L^_),mul_assoc _ (L^_)] at ht
      have hy : L^(toggleSet S j).card * g j = L^S.card := (toggle_ratio S j L hl').symm
      rwa [hy] at ht
    rw [moment_succ p z hz]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun j _ ↦ hu j).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,pow_succ,pow_succ]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (toggle_sum S d (by omega) L hl' he) (by unfold c; positivity)) ?_
    unfold t
    exact le_of_eq (by ring)


include hz hp hb in
theorem moment_bound (d : ℕ) (L : ℝ) (hl' : 1 ≤ L)
    (he : (n:ℝ) = L^2) (l : ℕ) (hd : S.card+l ≤ d) :
    |moment p z S l| * L^S.card ≤
      (((d:ℝ)+1)*L)^l + (n:ℝ)^l * ε * L^S.card :=
  bounded_moment p z hz S hp d (fun A ha _ ↦ hb A ha) L hl' he l hd

include hz hp in
theorem bounded_even (hn : 1 ≤ n) (d : ℕ)
    (hb' : ∀ A : Finset (Fin n), A.Nonempty → A.card ≤ 2*d → |expectation p (monomial z A)| ≤ ε) :
    (expectation p fun x ↦ (margin z x ^ 2)^d) ≤
      (((2*(d:ℝ)+1)^2)*(n:ℝ))^d + (n:ℝ)^(2*d) * ε := by
  let L := Real.sqrt n
  have h1 : 1 ≤ L := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hl' : (n:ℝ) = L^2 := (Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)).symm
  have hu := bounded_moment p z hz ∅ hp (2*d) hb' L h1 hl' (2*d) (by simp)
  simp only [moment,monomial,Finset.prod_empty,mul_one,Finset.card_empty,pow_zero,
    Nat.cast_mul 2 d,Nat.cast_ofNat,pow_mul,mul_pow,← hl'] at hu
  simp only [mul_pow,pow_mul]
  exact (le_abs_self _).trans hu

include hz hp hb in
theorem even_bound (hn : 1 ≤ n) (d : ℕ) :
    (expectation p fun x ↦ (margin z x ^ 2)^d) ≤
      (((2*(d:ℝ)+1)^2)*(n:ℝ))^d + (n:ℝ)^(2*d) * ε :=
  bounded_even p z hz hp hn d (fun A ha _ ↦ hb A ha)

end Moments

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
