import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxStrips
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Pairwise sampling with a short list of possible parity words -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

noncomputable def halves (m : ℕ) :
    Fin (2^(m+1)) ≃ Fin (2^m) ⊕ Fin (2^m) :=
  Fintype.equivOfCardEq (by simp [pow_succ,mul_two])

noncomputable def grid : (m : ℕ) → Prediction.Bits n → (Fin m → Prediction.Bits n) → Fin (2^m) → Prediction.Bits n
  | 0, r, _, _ => r
  | m+1, r, a, i => Sum.elim (grid m r (a ∘ Fin.succ))
      (grid m (Parity.combine r (a 0)) (a ∘ Fin.succ)) (halves m i)

noncomputable def total (m : ℕ) (f : Prediction.Bits n → ℝ) (r : Prediction.Bits n) (a : Fin m → Prediction.Bits n) :=
  ∑ i, f (grid m r a i)

theorem total_step (m : ℕ) (f : Prediction.Bits n → ℝ) (r x : Prediction.Bits n) (a : Fin m → Prediction.Bits n) :
    total (m+1) f r (Fin.cons x a) = total m f r a + total m f (Parity.combine r x) a := by
  unfold total
  rw [← (halves m).symm.sum_comp,Fintype.sum_sum_type]
  simp [grid,Function.comp_def]

theorem shift_mean (r : Prediction.Bits n) (f : Prediction.Bits n → ℝ) :
    (𝔼 x, f (Parity.combine r x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (flipBy r) _ _ (fun _ ↦ rfl)

theorem total_zero (m : ℕ) (f : Prediction.Bits n → ℝ) (hf : (𝔼 x, f x) = 0)
    (a : Fin m → Prediction.Bits n) : (𝔼 r, total m f r a) = 0 := by
  induction m with
  | zero => simpa [total,grid] using hf
  | succ m ih =>
    obtain ⟨⟨x,b⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) ↦ Prediction.Bits n)).surjective a
    change (𝔼 r, total (m+1) f r (Fin.cons x b)) = 0
    have he (r) : Parity.combine r x = Parity.combine x r := by
      funext i
      exact Bool.xor_comm _ _
    simp only [total_step,he,Finset.expect_add_distrib,ih,zero_add]
    exact (shift_mean x (fun r ↦ total m f r b)).trans (ih b)

theorem total_square (m : ℕ) (f : Prediction.Bits n → ℝ) (hf : (𝔼 x, f x) = 0)
    (hv : (𝔼 x, f x ^ 2) ≤ 1) :
    (𝔼 a, 𝔼 r, total m f r a ^ 2) ≤ (2:ℝ)^m := by
  induction m with
  | zero => simpa [total,grid] using hv
  | succ m ih =>
    let F := fun a ↦ 𝔼 r, total (m+1) f r a ^ 2
    let e := Fin.consEquiv (fun _ : Fin (m+1) ↦ Prediction.Bits n)
    change (𝔼 a, F a) ≤ _
    rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl),
      ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
    have he (a : Fin m → Prediction.Bits n) : (𝔼 x, F (e (x,a))) =
        (𝔼 r, total m f r a ^ 2) + (𝔼 r, total m f r a ^ 2) := by
      change (𝔼 x, 𝔼 r, total (m+1) f r (Fin.cons x a) ^ 2) = _
      rw [Finset.expect_comm]
      simp only [total_step,add_sq,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect,shift_mean _ (fun r ↦ total m f r a),
        shift_mean _ (fun r ↦ total m f r a ^ 2),total_zero m f hf,mul_zero,add_zero]
    simp only [he,Finset.expect_add_distrib,pow_succ (2:ℝ) m]
    linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
