import FormalProof4FHE.LWE.GSWOneCircularExposedGroupsCoordinates

/-! # A centered expansion for the probability of avoiding every marked position -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExposedGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open UniformCharge (eval)

/-! ## Controlling terms that involve too many coordinates -/

section
variable {X : Type} [Fintype X]

theorem monotone (Z : ProbComp X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation Z f ≤ expectation Z g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem small (Z : ProbComp X) {f : X → ℝ} (h : ∀ x, |f x| ≤ 1) : |expectation Z f| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← expectation_const Z 1]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem distribute {J : Type} (Z : ProbComp X) (S : Finset J) (f : J → X → ℝ) :
    expectation Z (fun x ↦ ∑ i ∈ S, f i x) = ∑ i ∈ S, expectation Z (f i) := by
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_comm

end

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "Idx" => Fin n
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "Dets" => Fin (dimension k) → ViewObserver k

theorem signs (D : offer) (x : Obs) : |sign k D x| ≤ 1 := by
  have hp : 0 ≤ eval k D x := ENNReal.toReal_nonneg
  have hh : eval k D x ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [sign,abs_le]
  constructor <;> linarith

noncomputable def term (F : offer) (D : Dets) (T : Where) (s : Seq) (x : Obs) :=
  eval k F x * ∏ i ∈ T, sign k (D (s i)) x

theorem bounded (e : Grid) (F : offer) (D : Dets) (T : Where) :
    cost k e (term k F D T) ≤ 2 := by
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  have hh (s : Seq) (x : Obs) : |term k F D T s x| ≤ 1 := by
    rw [term,abs_mul]
    have hp : |eval k F x| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ eval k F x from ENNReal.toReal_nonneg)]
      exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
    have ha : |∏ i ∈ T, sign k (D (s i)) x| ≤ 1 := by
      refine Finset.prod_induction _ (fun a : ℝ ↦ |a| ≤ 1) ?_ (by simp) (fun _ _ ↦ signs k _ x)
      intro a b h₁ h₂
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul hp ha (by positivity) zero_le_one
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  rw [gap]
  refine (abs_sub _ _).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (small _ (fun _ ↦ hh _ _))
    ((Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ hh _ _)))

noncomputable def clean (D : Dets) (s : Seq) (x : Obs) :=
  ∏ i, (1 - eval k (D (s i)) x)

theorem expansion (F : offer) (D : Dets) (s : Seq) (x : Obs) :
    2^n * (eval k F x * clean k D s x) = ∑ T : Where, term k F D T s x := by
  have he (i : Idx) : 2 * (1 - eval k (D (s i)) x) = 1 + sign k (D (s i)) x := by
    rw [sign]
    ring
  rw [mul_left_comm,clean,← show (∏ _ : Idx, (2:ℝ)) = 2^n by simp,
    ← Finset.prod_mul_distrib]
  simp only [he,Finset.prod_one_add,Finset.powerset_univ,Finset.mul_sum,term]

theorem expand_cost (F : offer) (D : Dets) (e : Grid) :
    2^n * cost k e (fun s x ↦ eval k F x * clean k D s x) ≤
      ∑ T : Where, cost k e (term k F D T) := by
  rw [cost,Finset.mul_expect]
  simp only [cost,← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^n by positivity),← abs_mul,gap,mul_sub,
    ← expectation_const_mul,Finset.mul_expect]
  simp only [expansion,distribute,Finset.expect_sum_comm,← Finset.sum_sub_distrib,gap]
  exact Finset.abs_sum_le_sum_abs _ _

end

/-! ## Counting the terms beyond the disclosure limit -/

section
variable (k : ℕ) {n : ℕ}
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "Dets" => Fin (dimension k) → ViewObserver k

noncomputable def loss (n : ℕ) (δ : ℝ) :=
  (2:ℝ)^n * (2^n * δ) + 2 * (2*n)^m

theorem sum_bound (hm : m ≤ n) {δ : ℝ} (hp : 0 ≤ δ) (f : Where → ℝ)
    (hl : ∀ T, T.card + m ≤ n → f T ≤ 2^n*δ) (hu : ∀ T, f T ≤ 2) :
    (∑ T, f T) ≤ loss k n δ := by
  let flip : Equiv.Perm (Where) := ⟨fun T ↦ Tᶜ,fun T ↦ Tᶜ,compl_compl,compl_compl⟩
  rw [← Equiv.sum_comp flip f]
  calc
    _ ≤ ∑ T : Where, ((2:ℝ)^n*δ + if T.card ≤ m then 2 else 0) := by
      apply Finset.sum_le_sum
      intro T _
      split
      · exact (hu _).trans (le_add_of_nonneg_left (by positivity))
      next h =>
        rw [add_zero]
        refine hl _ ?_
        change (Tᶜ).card + m ≤ n
        rw [Finset.card_compl,Fintype.card_fin]
        have : T.card ≤ n := by simpa using T.card_le_univ
        omega
    _ ≤ _ := by
      have hc : ((SparseClique.few n m).card:ℝ) ≤ (2*(n:ℝ))^m := by
        have he := (SparseClique.few_le m hm).trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow n m))
        rw [← mul_pow,mul_comm] at he
        exact_mod_cast he
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        Finset.card_univ,Fintype.card_finset,Fintype.card_fin,loss]
      simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact add_le_add le_rfl (by rw [mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_left hc (by norm_num))

theorem finite {b u r : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    (hp : 0 ≤ δ) (hm : m ≤ n) (e : Grid)
    (D : Dets) (hd : ∀ i, Mixture wire (D i) u)
    (F : offer) (hf : Mixture wire F r) (hr : r + n*(u+2) ≤ b) :
    2^n * cost k e (fun s x ↦ eval k F x * clean k D s x) ≤ loss k n δ := by
  refine (expand_cost k F D e).trans <| sum_bound k hm hp _ ?_ (bounded k e F D)
  intro T ht
  have hn : T.card ≤ n := by omega
  refine le_trans (signed k hu ht e D hd T (Finset.Subset.refl T) (fun _ ↦ F) (fun _ ↦ hf)
    (fun _ _ _ ↦ rfl) ((Nat.add_le_add_left (Nat.mul_le_mul_right (u+2) hn) _).trans hr)) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hp

end

end FormalProof4FHE.LWE.GSWOneCircular.ExposedGroups
