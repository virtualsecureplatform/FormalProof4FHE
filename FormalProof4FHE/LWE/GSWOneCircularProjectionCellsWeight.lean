import FormalProof4FHE.LWE.GSWOneCircularOrientationResidualTail

/-! # Testing at a fixed value of a dithered projection -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionCells
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean rawMean maskedGap)
open NativeDisclosure (showBits restored)
open NativeWindow (Clean Shared Wide sample sample_size)
open OrientationBudget (rounds price ratio)
open ProjectionSize (marked reference Transfer Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean deviation)
open HelperEntropy (exchange)

/-! ## The likelihood ratio at a reported projection value -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => (Fintype.card G : ℝ)
local notation "Rows" => Fin n → G
local notation "Fn" => (Fin n → G) → Bits n → ℝ
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

/-- A likelihood ratio at the reported group element z, with dithering D. -/
noncomputable def weight (D : G → G) (z : G) (T : Rows) (s : Bits n) :=
  1 + K * deviation D (z - binarySubsetSum T s)

def Compatible (D : G → G) (z : G) (T : Rows) (s : Bits n) :=
  ∃ u, z = binarySubsetSum T s + D u

theorem weight_eq (D : G → G) (z : G) (T : Rows) (s : Bits n) :
    weight D z T s = K * (𝔼 u, if z = binarySubsetSum T s + D u then (1:ℝ) else 0) := by
  rw [weight,deviation,mul_sub,mul_one_div,div_self (by positivity)]
  simp only [sub_eq_iff_eq_add']
  ring

theorem nonnegative (D : G → G) (z : G) (T : Rows) (s : Bits n) :
    0 ≤ weight D z T s := by
  rw [weight_eq]
  exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num)

theorem off {D : G → G} {z : G} {T : Rows} {s : Bits n} (h : ¬ Compatible D z T s) :
    weight D z T s = 0 := by
  have he (u) : z ≠ binarySubsetSum T s + D u := fun hh ↦ h ⟨u,hh⟩
  simp [weight_eq,he]

noncomputable def cell (D : G → G) (z : G) (F : Fn) (T : Rows) :=
  (𝔼 s, weight D z T s * F T s) - 𝔼 s, F T s

theorem cell_eq (D : G → G) (z : G) (F : Fn) (T : Rows) :
    cell D z F T = K * 𝔼 s, deviation D (z - binarySubsetSum T s) * F T s := by
  simp only [cell,weight,add_mul,one_mul,mul_assoc,Finset.expect_add_distrib,
    ← Finset.mul_expect,add_sub_cancel_left]

theorem sum_cells (D : G → G) (J : Test) :
    (𝔼 s, correlated D J s) - (𝔼 s, independentMean J s) =
      𝔼 z, 𝔼 T, cell D z (fun U s ↦ J U z s) T := by
  simp only [correlated,independentMean,← Finset.expect_sub_distrib,cell_eq]
  conv_rhs => rw [Finset.expect_comm]
  conv_lhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  rw [← Finset.mul_expect,Finset.expect_comm (Finset.univ : Finset G),Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.expect_sub_distrib]
  exact (NativeBias.integrate D (binarySubsetSum T s) (fun z ↦ J T z s)).symm

end

section

variable {X Y : Type} {a b : ℕ} {F : X → Y → ℝ}
open NativeSparse (Tree Random)

theorem tree_mul (h : Tree a b F) (p : X → ℝ) (hp : ∀ x, |p x| ≤ 1) :
    Tree a b (fun x y ↦ p x * F x y) := by
  induction h with
  | leaf u v hu hv =>
    simp only [← mul_assoc]
    exact .leaf (fun x ↦ p x * u x) v (fun x ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hu x)).trans (hp x)) hv
  | left t _ _ l r =>
    simp only [mul_ite]
    exact .left t l r
  | right t _ _ l r =>
    simp only [mul_ite]
    exact .right t l r

theorem random_mul (h : Random a b F) (p : X → ℝ) (hp : ∀ x, |p x| ≤ 1) :
    Random a b (fun x y ↦ p x * F x y) := by
  obtain ⟨I,hi,m,f,hm,hs,hf,he⟩ := h
  refine ⟨I,hi,m,_,hm,hs,fun i ↦ tree_mul (hf i) p hp,?_⟩
  intro x y
  simp only [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end

section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "Fn" => (Fin n → G) → Bits n → ℝ

theorem absolute {r k : ℕ} (D : G → G) (hD : NativeCube.Representative r D)
    (z : G) (F : Fn)
    (h : ∀ p : (Rows) → ℝ, (∀ T, |p T| ≤ 1) →
      NativeRows.Pass r k (fun T s ↦ p T * F T s)) :
    (𝔼 T, |cell D z F T|) ≤ (1/2:ℝ)^k := by
  let p := fun T ↦ if cell D z F T < 0 then (-1:ℝ) else 1
  have hp (T) : |p T| ≤ 1 := by unfold p; split <;> norm_num
  let f := fun (_ : Bits n) y ↦ deviation D (z+y)
  have hf (s y) : |f s y| ≤ 1 := NativeBias.deviation_bound _ _
  have hb (s) : NativeCube.Balanced r (f s) := by
    intro y
    simp only [f,← add_assoc,NativeCube.deviation_balanced _ hD _]
  refine le_trans ?_ (h p hp f hf hb)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  have he : |cell D z F T| = p T * cell D z F T := by
    unfold p
    split
    · rw [abs_of_neg (by assumption),neg_one_mul]
    rw [abs_of_nonneg (by linarith),one_mul]
  rw [he,cell_eq,mul_left_comm,Finset.mul_expect]
  simp only [f,sub_eq_add_neg,mul_left_comm (p T)]
  exact le_rfl

end

/-! ## Approximations on the compatible secret inputs -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "Fn" => (Fin n → G) → Bits n → ℝ

/-- The approximation only has to cover secrets compatible with the
reported value. The last term checks the mean on uniform secret inputs. -/
noncomputable def cost (J V W : Fn) (T : Rows) :=
  (𝔼 s, W T s) + |(𝔼 s, J T s) - 𝔼 s, V T s|

theorem residual (D : G → G) (z : G) (J V W : Fn) (T : Rows)
    (h : ∀ s, Compatible D z T s → |J T s - V T s| ≤ W T s) :
    |cell D z J T| ≤ |cell D z V T| + |cell D z W T| + cost J V W T := by
  have he : |(𝔼 s, weight D z T s * J T s) - 𝔼 s, weight D z T s * V T s| ≤
      𝔼 s, weight D z T s * W T s := by
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
    by_cases hs : Compatible D z T s
    · rw [← mul_sub,abs_mul,abs_of_nonneg (nonnegative D z T s)]
      exact mul_le_mul_of_nonneg_left (h s hs) (nonnegative D z T s)
    simp [off hs]
  unfold cell cost
  refine (abs_sub_le _ _ _).trans (add_le_add he
    (abs_sub_le _ (𝔼 s, V T s) _)) |>.trans ?_
  rw [abs_sub_comm (𝔼 s, V T s) (𝔼 s, J T s)]
  linarith only [le_abs_self ((𝔼 s, weight D z T s * W T s) - 𝔼 s, W T s)]

theorem estimate (D : G → G) (z : G) (J V W : Fn) {a b : ℝ}
    (hv : (𝔼 T, |cell D z V T|) ≤ a) (hw : (𝔼 T, |cell D z W T|) ≤ b)
    (h : ∀ T s, Compatible D z T s → |J T s - V T s| ≤ W T s) :
    (𝔼 T, |cell D z J T|) ≤ a + b + 𝔼 T, cost J V W T := by
  refine le_trans (Finset.expect_le_expect fun T _ ↦ residual D z J V W T (h T)) ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib]
  exact add_le_add (add_le_add hv hw) le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionCells
