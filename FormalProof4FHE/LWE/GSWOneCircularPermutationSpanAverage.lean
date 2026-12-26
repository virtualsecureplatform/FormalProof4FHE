import FormalProof4FHE.LWE.GSWOneCircularPermutationSpanDensity

/-! # Factoring and normalizing the projected squared norm -/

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

/-! ## A common factorization of all permutation-averaged squared norms -/

section

variable {n b : ℕ}
local notation "K" => Bits n
local notation "Pairs" => Bits n × Bits n
local notation "labels" => Fin n → Fin b
local notation "kernel" => Bits n → Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

local notation "C" => (Fintype.card G:ℝ)

noncomputable def energy (P : kernel) (u : Data) :=
  ∑ j, lin (fun s ↦ P s j) u ^ 2

noncomputable def average (L : labels) (P : kernel) (u : Data) :=
  𝔼 e : moves L, energy P (act e u)

theorem energy_le (P : kernel) :
    (𝔼 u : Data, energy P u) ≤ C * NativeSpan.mass P := by
  unfold energy
  rw [Finset.expect_sum_comm,NativeSpan.mass,Finset.sum_comm (f := fun i j ↦ P i j ^ 2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ lin_square (fun s ↦ P s j)

theorem average_le (L : labels) (P : kernel) :
    (𝔼 u : Data, average L P u) ≤ C * NativeSpan.mass P := by
  unfold average
  rw [Finset.expect_comm]
  simp only [act_mean,Finset.expect_const Finset.univ_nonempty]
  exact energy_le P

theorem average_nonneg (L : labels) (P : kernel) (u : Data) : 0 ≤ average L P u :=
  Finset.expect_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem expand (a : K → ℝ) (u : Data) :
    lin a u ^ 2 = ∑ p : Pairs, (a p.1 * a p.2) * (weight u p.1 * weight u p.2) := by
  rw [lin,sq,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

noncomputable def bucket (L : labels) (P : kernel) (c : Code L) :=
  ∑ j, ∑ p : Pairs, if code L p = c then P p.1 j * P p.2 j else 0

theorem average_eq (L : labels) (P : kernel) (u : Data) :
    average L P u = ∑ c : Code L, bucket L P c * lookup L u c := by
  simp only [average,energy,expand,Finset.expect_sum_comm,← Finset.mul_expect,bucket,
    Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,lookup_eq,pair]

end

/-! ## Normalizing by the local projection cost -/

section

variable {n b : ℕ}
local notation "labels" => Fin n → Fin b
local notation "kernel" => Bits n → Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

local notation "C" => (Fintype.card G:ℝ)
local notation "family" => ((Fin n → G) × G) → Bits n → Bits n → ℝ

theorem mass_nonneg (P : kernel) : 0 ≤ NativeSpan.mass P :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem zero_average (L : labels) (P : kernel) (u : Data) (hp : NativeSpan.mass P = 0) :
    average L P u = 0 := by
  have h : ∀ s t, P s t = 0 := by
    intro s t
    have ht := Finset.single_le_sum (s := Finset.univ) (f := fun i ↦ ∑ j, P i j^2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
    have hs := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ P s j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)
    exact sq_eq_zero_iff.mp (le_antisymm ((hs.trans ht).trans_eq hp) (sq_nonneg _))
  simp [average,energy,lin,h]

noncomputable def scaled (L : labels) (P : family) : Matrix (Data) (Data) ℝ :=
  Matrix.of fun u v ↦ average L (P u) v / NativeSpan.mass (P u)

theorem scaled_rank (L : labels) (P : family) : (scaled L P).rank ≤ Fintype.card (Code L) := by
  let A : Matrix (Data) (Code L) ℝ := Matrix.of fun u c ↦
    bucket L (P u) c / NativeSpan.mass (P u)
  let B : Matrix (Code L) (Data) ℝ := Matrix.of fun c v ↦ lookup L v c
  have he : scaled L P = A * B := by
    ext u v
    simp only [scaled,Matrix.of_apply,average_eq,Matrix.mul_apply,A,B,Finset.sum_div,div_mul_eq_mul_div]
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

theorem scaled_mean (L : labels) (P : family) :
    (𝔼 u, scaled L P u u) ≤ Fintype.card (Code L) * C := by
  have hr : ((scaled L P).rank : ℝ) ≤ Fintype.card (Code L) := Nat.cast_le.mpr (scaled_rank L P)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ C))
  have hn (u v : Data) : 0 ≤ scaled L P u v :=
    div_nonneg (average_nonneg L (P u) v) (mass_nonneg (P u))
  refine diagonal_mean (scaled L P) hn (by positivity : 0 ≤ C) ?_
  intro u
  simp only [scaled,Matrix.of_apply,← Finset.expect_div]
  rcases eq_or_lt_of_le (mass_nonneg (P u)) with h|h
  · rw [← h,div_zero]; positivity
  exact (div_le_iff₀ h).mpr (average_le L (P u))

end

end FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
