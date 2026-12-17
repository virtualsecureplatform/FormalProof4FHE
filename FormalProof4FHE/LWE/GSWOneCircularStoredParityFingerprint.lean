import FormalProof4FHE.LWE.GSWOneCircularStoredParityTopBit

/-! # Uniqueness from the most significant bits of ordinary public bodies -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Fingerprint
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

def delta (s t : Secret k) (A : AType) (e : Body k) (j : Fin L) :=
  xor (TopBit.tag k (TopBit.phase k s A j + e (atRow j))) (TopBit.tag k (TopBit.phase k t A j))

noncomputable def matchesAll (s t : Secret k) (A : AType) (e : Body k) : ℝ :=
  if ∀ j, delta k s t A e j = false then 1 else 0

noncomputable def move (i : Fin N) (u : Bits L) : AType :=
  Matrix.of fun a ↦ if a = i then
    Function.extend atRow (fun j ↦ if u j then (↑H : R) else 0) 0 else 0

theorem shift (s : Secret k) (A : AType) (i : Fin N) (u : Bits L) (j : Fin L) :
    TopBit.phase k s (A + move k i u) j =
      TopBit.phase k s A j + (if s i && u j then (↑H : R) else 0) := by
  unfold TopBit.phase
  rw [vecMul_add,Pi.add_apply]
  congr 1
  simp only [vecMul,dotProduct,move,of_apply,ite_apply,Function.Injective.extend_apply
    (TopBit.injective k),Pi.zero_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,binaryEmbed]
  cases s i <;> cases u j <;> simp

theorem translated (s t : Secret k) (A : AType) (e : Body k) (i : Fin N)
    (hi : s i ≠ t i) (u : Bits L) :
    matchesAll k s t (A + move k i u) e = if u = delta k s t A e then 1 else 0 := by
  have hh (j : Fin L) :
      delta k s t (A + move k i u) e j = false ↔ u j = delta k s t A e j := by
    unfold delta
    rw [shift,shift,add_right_comm (TopBit.phase k s A j)]
    cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
    all_goals
      cases u j <;> simp only [Bool.and_false,Bool.and_true,Bool.false_eq_true,
        ite_true,ite_false,add_zero,TopBit.flip]
      all_goals cases TopBit.tag k (TopBit.phase k s A j + e (atRow j)) <;> cases TopBit.tag k (TopBit.phase k t A j) <;> decide
  simp only [matchesAll,hh,← funext_iff]

theorem chance (s t : Secret k) (e : Body k) (ht : t ≠ s) :
    (𝔼 A, matchesAll k s t A e) = (1/2:ℝ)^L := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ht)
  have h (u : Bits L) : (𝔼 A, matchesAll k s t (A + move k i u) e) =
      𝔼 A, matchesAll k s t A e :=
    Fintype.expect_equiv (Equiv.addRight (move k i u)) _ _ fun _ ↦ rfl
  calc
    _ = 𝔼 u, 𝔼 A, matchesAll k s t (A + move k i u) e := by
      simp only [h,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have he (A : AType) : (𝔼 u, matchesAll k s t (A + move k i u) e) = (1/2:ℝ)^L := by
        simp_rw [translated k s t A e i hi]
        rw [Fintype.expect_eq_sum_div_card]
        simp [Bits,one_div]
      simp only [he,Finset.expect_const Finset.univ_nonempty]

noncomputable def bad (s : Secret k) (A : AType) (e : Body k) :=
  ∑ t : Secret k, if t = s then 0 else matchesAll k s t A e

theorem nn (s : Secret k) (A : AType) (e : Body k) : 0 ≤ bad k s A e := by
  refine Finset.sum_nonneg fun t _ ↦ ?_
  unfold matchesAll
  split_ifs <;> norm_num

theorem pay (s t : Secret k) (A : AType) (e : Body k)
    (hne : t ≠ s) (h : ∀ j, delta k s t A e j = false) : 1 ≤ bad k s A e := by
  unfold bad
  refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦
    if u = s then 0 else matchesAll k s u A e) (fun _ _ ↦ ?_) (Finset.mem_univ t))
  · simp [hne,matchesAll,h]
  unfold matchesAll
  split_ifs <;> norm_num

theorem sound (s : Secret k) (e : Body k) :
    (𝔼 A, bad k s A e) ≤ (1/2:ℝ)^k := by
  unfold bad
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : Secret k, (1/2:ℝ)^L) (Finset.sum_le_sum fun t _ ↦ ?_) ?_
  · by_cases h : t = s
    · simp only [h,ite_true,Finset.expect_const Finset.univ_nonempty]; positivity
    simp only [h,ite_false,chance k s t e h,le_refl]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (Secret k) : ℝ) = (2:ℝ)^N := by simp [Secret,Bits]
  rw [hc,TopBit.length,pow_add,← mul_assoc,← mul_pow]
  norm_num

noncomputable def failures (s : Secret k) (A : AType) (e : Body k) :=
  ∑ j : Fin L, TopBit.miss k (e (atRow j)) (TopBit.phase k s A j)

theorem stable (hk : 1 ≤ k) (s : Secret k) (hs : s ≠ Swap.fallback k) (e : Body k)
    (he : ∀ i, (centeredRepr (e i)).natAbs ≤ wideRadius k) :
    (𝔼 A, failures k s A e) ≤ (L:ℝ) * (3 * (1/2:ℝ)^k) := by
  unfold failures
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : Fin L, 3 * (1/2:ℝ)^k) (Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
  rw [TopBit.uniform k s hs]
  exact TopBit.error k hk _ (he _)

theorem missed (s : Secret k) (A : AType) (e : Body k)
    (h : ¬∀ j, delta k s s A e j = false) : 1 ≤ failures k s A e := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦
    TopBit.miss k (e (atRow u)) (TopBit.phase k s A u)) (fun _ _ ↦ ?_) (Finset.mem_univ j))
  · unfold TopBit.miss
    split
    · rename_i he; simp [delta,he] at hj
    exact le_rfl
  unfold TopBit.miss
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Fingerprint
