import FormalProof4FHE.LWE.GSWOneCircularMaskOrbitProtocols

/-! # Projection bounds and the cost of a uniform error -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean act weight bias energy average)
open NativeSpan (applyRow matrix_kernel)
open NativeProtocol (Approx)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open NativeWindow (prepare sample post_score)
open HelperEntropy (padding exchange)
open NativeBias (coins pay takeRows)
open ProjectionSize (payoff simulate low)
open FormalProof4FHE.BlockBinary

/-! ## An independent comparison matrix at every realized table -/

section

variable {n b : ℕ}
local notation "kernel" => Bits n → Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "N" => (Fintype.card (Bits n):ℝ)
local notation "C" => (Fintype.card G:ℝ)
local notation "Panel" => (moves L) → Bits n → ℝ
local notation "family" => ((Fin n → G) × G) → (moves L) → Bits n → ℝ

/-- The matrix can depend on the entire table and target, including
the originally sampled order of the rows. -/
noncomputable def gap (u : Data) (A : Panel) := 𝔼 p : moves L, bias (act p u) (A p)

def Good (r : ℕ) (A : Panel) :=
  (Matrix.of A).rank ≤ r ∧ ∀ p s, |A p s| ≤ 1

theorem gap_le (u : Data) (A : Panel) (ha : ∀ p s, |A p s| ≤ 1)
    (P : kernel) (hp : ∀ p s, A p s = applyRow P s (A p)) :
    gap L u A ^ 2 ≤ average L P u / N := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [PermutationSpan.average,Finset.expect_div]
  exact Finset.expect_le_expect fun p _ ↦ PermutationSpan.bias_sq (act p u) (A p) (ha p) P (hp p)

theorem mean_square (A : family) {r : ℕ} (ha : ∀ u, Good L r (A u)) :
    (𝔼 u, gap L u (A u) ^ 2) ≤ Fintype.card (Code L) * C * r / N := by
  choose P hP hp using fun u ↦ matrix_kernel (Matrix.of (A u))
  have he (u : Data) : gap L u (A u)^2 ≤ PermutationSpan.scaled L P u u * r / N := by
    refine (gap_le L u (A u) (ha u).2 (P u) (hp u)).trans (div_le_div_of_nonneg_right
      ?_ (by positivity))
    rw [PermutationSpan.scaled,Matrix.of_apply]
    rcases eq_or_lt_of_le (PermutationSpan.mass_nonneg (P u)) with h|h
    · rw [PermutationSpan.zero_average L (P u) u h.symm,zero_div,zero_mul]
    have hr : NativeSpan.mass (P u) ≤ r := by rw [hP]; exact Nat.cast_le.mpr (ha u).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr
      (div_nonneg (PermutationSpan.average_nonneg L (P u) u) h.le))
    rw [div_mul_cancel₀ _ h.ne']
  refine (Finset.expect_le_expect (fun u _ ↦ he u)).trans ?_
  rw [← Finset.expect_div,← Finset.expect_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (PermutationSpan.scaled_mean L P) (by positivity)) (by positivity)

end

/-! ## Controlling approximation errors without a factor for the number of targets -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "Panel" => (moves L) → Bits n → ℝ

noncomputable def variation (u : Data) :=
  𝔼 p : moves L, 𝔼 s, |PermutationSpan.weight (act p u) s|

theorem weight_lower (u : Data) (s : K) : -1 ≤ PermutationSpan.weight u s := by
  rw [PermutationSpan.weight]
  split <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G)]

theorem weight_mean (s : K) : (𝔼 u : Data, |PermutationSpan.weight u s|) ≤ 2 := by
  have hh : (𝔼 u : Data, PermutationSpan.weight u s) = 0 := by
    simpa [NativeHints.deviation] using
      PermutationSpan.weight_pair (fun _ : Data ↦ 1) s
  have hl (u : Data) : |PermutationSpan.weight u s| ≤ PermutationSpan.weight u s + 2 := by
    rw [abs_le]
    constructor <;> linarith [weight_lower u s]
  refine (Finset.expect_le_expect fun u _ ↦ hl u).trans_eq ?_
  rw [Finset.expect_add_distrib,hh,zero_add,Finset.expect_const Finset.univ_nonempty]

theorem variation_le : (𝔼 u : Data, variation L u) ≤ 2 := by
  unfold variation
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun p _ ↦ ?_
  rw [PermutationSpan.act_mean p (fun u : Data ↦ 𝔼 s, |PermutationSpan.weight u s|),Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ weight_mean s

theorem error (u : Data) (A B : Panel) {ε : ℝ}
    (h : ∀ p s, |A p s - B p s| ≤ ε) :
    |gap L u A - gap L u B| ≤ variation L u * ε := by
  simp only [gap,PermutationSpan.bias,variation,← Finset.expect_sub_distrib,← mul_sub,
    Finset.expect_mul]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun p _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h p s) (abs_nonneg _)

noncomputable def widthOf (A B : Panel) := 𝔼 p : moves L, 𝔼 s, (B p s - A p s)

theorem ordered (u : Data) (A B : Panel) (h : ∀ p s, A p s ≤ B p s) :
    gap L u A - gap L u B ≤ widthOf L A B := by
  simp only [gap,PermutationSpan.bias,widthOf,← Finset.expect_sub_distrib,← mul_sub]
  refine Finset.expect_le_expect fun p _ ↦ Finset.expect_le_expect fun s _ ↦ ?_
  exact (mul_le_mul_of_nonpos_right (weight_lower _ _) (sub_nonpos.mpr (h p s))).trans_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitCover
