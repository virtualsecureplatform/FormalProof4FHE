import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowRetain

/-! # Conditioning independent guesses on the visible rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


def splice (P : Edge k → Prop) [DecidablePred P] (b c : Coins k) : Coins k :=
  fun j ↦ if P j then c j else b j

def spliceEquiv (P : Edge k → Prop) [DecidablePred P] :
    Coins k × Coins k ≃ Coins k × Coins k where
  toFun x := (splice k P x.1 x.2,splice k P x.2 x.1)
  invFun x := (splice k P x.1 x.2,splice k P x.2 x.1)
  left_inv x := by ext j <;> simp only [splice] <;> split <;> rfl
  right_inv x := by ext j <;> simp only [splice] <;> split <;> rfl

theorem forced_bit (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (y : NoiseT) (c : Coins k) (j : Edge k)
    (h : rowMatch k R s j (y j) (c j)) (hv : visibleEdge k R s y j) : c j = s j.val.2 := by
  obtain ⟨ha,hn⟩ := hv
  have hn' : ¬R j (y j + embedDigit k 1) (y j) := fun h' ↦ hn (hr.2 j _ _ h')
  cases hc : c j <;> cases hd : s j.val.2 <;>
    simp [rowMatch,productBit,guessLabel,binaryEmbed,ha,hc,hd,hn,hn'] at h ⊢

theorem retain_le (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (y : NoiseT) (F : Coins k → ℝ) (hf : ∀ b, 0 ≤ F b) :
    (𝔼 b, F (retainVisible k R s y b)) ≤ matchPrice k R s y * (𝔼 c, F c) := by
  let M := fun c : Coins k ↦ ∏ j, flag (rowMatch k R s j (y j) (c j))
  have hp : 0 ≤ matchPrice k R s y :=
    Finset.prod_nonneg (fun j _ ↦ price_nonneg k R s j _)
  have he : (𝔼 b, F (retainVisible k R s y b)) =
      matchPrice k R s y * (𝔼 x : Coins k × Coins k, F (retainVisible k R s y x.1) * M x.2) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp only [← Finset.mul_expect,← Finset.expect_mul]
    have hm : matchPrice k R s y * (𝔼 c, M c) = 1 := match_price k R hr s y
    rw [mul_left_comm,hm,mul_one]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hp
  let P := visibleEdge k R s y
  have ht : (𝔼 c, F c) = 𝔼 x : Coins k × Coins k, F (splice k P x.1 x.2) := by
    have hx : (𝔼 c, F c) = 𝔼 x : Coins k × Coins k, F x.1 := by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      simp only [Finset.expect_const Finset.univ_nonempty]
    exact hx.trans (Fintype.expect_equiv (spliceEquiv k P) _ (fun x ↦ F x.1) (fun _ ↦ rfl)).symm
  rw [ht]
  apply Finset.expect_le_expect
  rintro ⟨b,c⟩ _
  by_cases h : ∀ j, rowMatch k R s j (y j) (c j)
  · have hx : splice k P b c = retainVisible k R s y b := by
      funext j
      simp only [splice,P,retainVisible]
      split
      · exact forced_bit k R hr s y c j (h j) (by assumption)
      rfl
    have hm : M c = 1 := Finset.prod_eq_one (fun j _ ↦ by simp [flag,h j])
    simp only [hm,hx,mul_one,le_refl]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hm : M c = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [flag,hj])
  simp only [hm,mul_zero]
  exact hf _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
