import FormalProof4FHE.LWE.GSWOneCircularBinaryAuxTransfer

/-! # Rank bounds for a uniform binary source inside any class -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SourceRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open RelativeMask (move localTest preserve Approx)
open RowAverages (profile)
open RowResponse (blend difference)

/-! ## Separating the all-zero secret -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
local notation "S" => I → Bool
local notation "Test" => (I → G) → G → ℝ
local notation "empty" => (fun _ : I ↦ false)

theorem bounded (D : Test) (hd : ∀ A z, |D A z| ≤ 1) (s : S) (z : G) :
    |profile D s z| ≤ 1 :=
  (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hd _ _)

theorem any_shift (D : Test) {r : ℕ} {η : ℝ} (h : NativeProtocol.Approx D r η)
    (hd : ∀ A z, |D A z| ≤ 1) (u v : (S) → G) :
    ∃ b : (S) → ℝ, (∑ s, b s ^ 2) ≤ 4 * ((r+1:ℕ):ℝ) ∧
      ∀ s, |difference D u v s| ≤ η + η + |b s| := by
  let w := fun s ↦ if s = empty then v s else u s
  obtain ⟨b,hb,he⟩ := RowResponse.approximate D h w v (by simp [w])
  have hn : 0 ≤ η := by
    obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := h
    exact (abs_nonneg _).trans (hh 0 0)
  refine ⟨fun s ↦ if s = empty then 2 else b s,?_,fun s ↦ ?_⟩
  · calc
      _ ≤ ∑ s, (b s ^ 2 + if s = empty then 4 else 0) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        dsimp only
        split <;> nlinarith [sq_nonneg (b s)]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
          ite_true,Nat.cast_add,Nat.cast_one]
        linarith
  by_cases h0 : s = empty
  · simp only [ite_eq_left h0,difference,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (abs_sub _ _).trans ((add_le_add (bounded D hd s _) (bounded D hd s _)).trans
      (by linarith))
  simpa only [w,difference,ite_eq_right h0] using he s

end

/-! ## Sampling without repetition inside an arbitrary class -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
local notation "S" => I → Bool
local notation "Test" => (I → G) → G → ℝ

theorem restrict_sum {X : Type} [Fintype X] (e : X → (S)) (hi : Function.Injective e)
    (b : (S) → ℝ) :
    (∑ x, b (e x) ^ 2) ≤ ∑ s, b s ^ 2 := by
  rw [← Finset.sum_image (f := fun s ↦ b s ^ 2) hi.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

theorem selected {J : Type} [Fintype J] {d : ℕ} (e : Bits d → (S))
    (hi : Function.Injective e) (a : (S) → J) (D : J → (Test))
    {r : ℕ} {η : ℝ} (h : ∀ j, NativeProtocol.Approx (D j) r η)
    (hd : ∀ j A z, |D j A z| ≤ 1) (u v : (S) → G) :
    (𝔼 x, |difference (D (a (e x))) u v (e x)|) ≤
      η + η + Real.sqrt (Fintype.card J * (4 * ((r+1:ℕ):ℝ) / 2^d)) := by
  choose b hb he using fun j ↦ any_shift (D j) (h j) (hd j) u v
  have ht (j : J) : (𝔼 x, b j (e x) ^ 2) ≤ 4 * ((r+1:ℕ):ℝ) / 2^d := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right ((restrict_sum e hi _).trans (hb j)) (by positivity)
  have hx := HintProfile.select (a ∘ e) (fun j x ↦ b j (e x) ^ 2) (fun _ _ ↦ sq_nonneg _) ht
  refine le_trans (b := 𝔼 x, (η + η + |b (a (e x)) (e x)|))
    (Finset.expect_le_expect fun x _ ↦ he _ _) ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  refine (CommonResponse.jensen _).trans ?_
  simpa only [sq_abs,Function.comp_apply] using hx

end

end FormalProof4FHE.LWE.GSWOneCircular.SourceRank
