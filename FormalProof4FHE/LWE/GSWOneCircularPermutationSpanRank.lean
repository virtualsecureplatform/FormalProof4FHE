import FormalProof4FHE.LWE.GSWOneCircularPermutationSpanAverage

/-! # An average rank inequality for the projection comparison -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open NativeSpan (mass applyRow matrix_kernel)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## Applying the local projection to the signed comparison -/

section

variable {n b : ℕ}
local notation "K" => Bits n
local notation "kernel" => Bits n → Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

local notation "N" => (Fintype.card (Bits n):ℝ)
local notation "column" => Bits n → ℝ

noncomputable def bias (u : Data) (f : column) := 𝔼 s, weight u s * f s

theorem bias_insert (u : Data) (f : column) (P : kernel) (hp : ∀ s, f s = applyRow P s f) :
    bias u f = (∑ j, lin (fun s ↦ P s j) u * f j) / N := by
  rw [bias,Fintype.expect_eq_sum_div_card]
  congr 1
  simp only [lin,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j s ↦ P s j * weight u s * f j)]
  apply Finset.sum_congr rfl
  intro s _
  conv_lhs => rw [hp s]
  rw [applyRow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem bias_sq (u : Data) (f : column) (hf : ∀ s, |f s| ≤ 1)
    (P : kernel) (hp : ∀ s, f s = applyRow P s f) :
    bias u f ^ 2 ≤ energy P u / N := by
  have hs : ∑ s, f s ^ 2 ≤ N := by
    have he (s : K) : f s ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hf s)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ he s))
  rw [bias_insert u f P hp,div_pow]
  refine (div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _
    (fun j ↦ lin (fun s ↦ P s j) u) f) (sq_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
    (sq_nonneg _)).trans_eq ?_
  change energy P u * N / N^2 = _
  field_simp

end

/-! ## A separate response space on every orbit -/

section

variable {n b : ℕ}
local notation "K" => Bits n
local notation "labels" => Fin n → Fin b
local notation "kernel" => Bits n → Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

local notation "C" => (Fintype.card G:ℝ)
local notation "N" => (Fintype.card (Bits n):ℝ)
local notation "joint" => ((Fin n → G) × G) → Bits n → ℝ
local notation "family" => ((Fin n → G) × G) → Bits n → Bits n → ℝ

noncomputable def orbit (L : labels) (F : joint) (u : Data) : Matrix (moves L) K ℝ :=
  Matrix.of fun e ↦ F (act e u)

noncomputable def orbitMean (L : labels) (F : joint) (u : Data) :=
  𝔼 e : moves L, |bias (act e u) (F (act e u))|

theorem orbitMean_eq (L : labels) (F : joint) :
    (𝔼 u, orbitMean L F u) = 𝔼 u, |bias u (F u)| := by
  unfold orbitMean
  rw [Finset.expect_comm]
  have he (e : moves L) := act_mean e (fun u ↦ |bias u (F u)|)
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem orbit_le (L : labels) (F : joint) (hf : ∀ u s, |F u s| ≤ 1)
    (u : Data) (P : kernel) (hp : ∀ e s, orbit L F u e s = applyRow P s (orbit L F u e)) :
    orbitMean L F u ^ 2 ≤ average L P u / N := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [average,Finset.expect_div]
  refine Finset.expect_le_expect fun e _ ↦ ?_
  rw [sq_abs]
  exact bias_sq (act e u) _ (hf _) P (hp e)

theorem orbit_sqrt (L : labels) (F : joint) (hf : ∀ u s, |F u s| ≤ 1)
    (P : family) (hp : ∀ u e s, orbit L F u e s = applyRow (P u) s (orbit L F u e)) (u : Data) :
    orbitMean L F u ≤ Real.sqrt (scaled L P u u) * Real.sqrt (NativeSpan.mass (P u) / N) := by
  have ha := average_nonneg L (P u) u
  have hm := mass_nonneg (P u)
  have hd : 0 ≤ scaled L P u u := div_nonneg ha hm
  rw [← Real.sqrt_mul hd]
  apply Real.le_sqrt_of_sq_le
  refine (orbit_le L F hf u (P u) (hp u)).trans_eq ?_
  rw [scaled,Matrix.of_apply,← mul_div_assoc]
  rcases eq_or_lt_of_le hm with h|h
  · rw [zero_average L (P u) u h.symm,zero_div,zero_div,zero_mul,zero_div]
  rw [div_mul_cancel₀ _ h.ne']

/-- Rank can vary both with the table and with the target. -/
theorem average_rank (L : labels) (F : joint) (hf : ∀ u s, |F u s| ≤ 1) :
    (𝔼 u, |bias u (F u)|)^2 ≤
      Fintype.card (Code L) * C * ((𝔼 u, ((orbit L F u).rank:ℝ)) / N) := by
  choose P hP hp using fun u ↦ matrix_kernel (orbit L F u)
  have hr := Finset.expect_le_expect (s := Finset.univ) fun u _ ↦ orbit_sqrt L F hf P hp u
  rw [orbitMean_eq] at hr
  refine (pow_le_pow_left₀ (Finset.expect_nonneg fun u _ ↦ abs_nonneg _) hr 2).trans ?_
  refine (Finset.expect_mul_sq_le_sq_mul_sq _ (fun u ↦ Real.sqrt (scaled L P u u))
    (fun u ↦ Real.sqrt (NativeSpan.mass (P u)/N))).trans ?_
  have hd (u : Data) : 0 ≤ scaled L P u u :=
    div_nonneg (average_nonneg L (P u) u) (mass_nonneg (P u))
  have hm (u : Data) : 0 ≤ NativeSpan.mass (P u) / N :=
    div_nonneg (mass_nonneg _) (by positivity)
  simp only [Real.sq_sqrt (hd _),Real.sq_sqrt (hm _)]
  simp only [hP,← Finset.expect_div]
  exact mul_le_mul_of_nonneg_right (scaled_mean L P)
    (div_nonneg (Finset.expect_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
