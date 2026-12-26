import FormalProof4FHE.LWE.GSWOneCircularOrbitCoverSecurity
import FormalProof4FHE.LWE.GSWOneCircularProjectionConcentrationCriterion

/-! # Averaging over the signed presentations of each subset sum -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrbitError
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
open ProjectionSize (low)
open ProjectionConcentration (actualScore baseline matching prior)
open NativeHybrid (negate relabel subset_shift)
open NativeOrientation (shiftedMean)
open NativeDisclosure (showBits)
open OrbitCover (Good gap)
open FormalProof4FHE.BlockBinary

/-! ## Averaging over equivalent presentations of the same subset sum -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "Data" => (Fin n → G) × G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

variable (L : Fin n → Fin b)

/- The output coordinate s is arbitrary. Each internal t is uniform. -/
noncomputable def symmetrize (J : Test) (y : G) (u : Data) (s : K) :=
  𝔼 t, J (negate (combine t s) u.1) (u.2 - binarySubsetSum u.1 (combine t s) + y) t

omit [Fintype G] in
theorem align (T : Rows) (s t : K) :
    binarySubsetSum T s - binarySubsetSum T (combine t s) =
      binarySubsetSum (negate (combine t s) T) t := by
  have he : combine (combine t s) s = t := by
    funext i
    cases ht : t i <;> cases hs : s i <;> simp [Parity.combine, ht, hs]
  rw [sub_eq_iff_eq_add]
  simpa only [he] using (subset_shift (combine t s) s T).symm

theorem on_sum (J : Test) (y : G) (a : K → ℝ) {ε : ℝ}
    (h : ∀ t, (𝔼 T, |a t - J T (binarySubsetSum T t + y) t|) ≤ ε) (s : K) :
    (𝔼 T, |(𝔼 t, a t) - symmetrize J y (T,binarySubsetSum T s) s|) ≤ ε := by
  simp only [symmetrize,align,← Finset.expect_sub_distrib]
  refine le_trans (Finset.expect_le_expect fun T _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ le_trans (le_of_eq ?_) (h t)
  apply Fintype.expect_equiv (relabel (combine t s))
  intro T
  rfl

theorem on_prior (J : Test) (y : G) (c : ℝ) {ε : ℝ}
    (h : ∀ t, (𝔼 z, 𝔼 T, |J T z t - c|) ≤ ε) (s : K) :
    (𝔼 u, |symmetrize J y u s - c|) ≤ ε := by
  have hh (u : Data) : |symmetrize J y u s - c| ≤
      𝔼 t, |J (negate (combine t s) u.1) (u.2 - binarySubsetSum u.1 (combine t s) + y) t - c| := by
    refine le_trans (le_of_eq ?_) (Finset.abs_expect_le _ _)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    rfl
  refine le_trans (Finset.expect_le_expect fun u _ ↦ hh u) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
  have ht := h t
  rw [Finset.expect_comm] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [PermutationSpan.split_mean]
  apply Fintype.expect_equiv (relabel (combine t s))
  intro T
  apply Fintype.expect_equiv ((Equiv.subRight (binarySubsetSum T (combine t s))).trans
    (Equiv.addRight y))
  intro z
  rfl

end

/-! ## Measuring the error of one matrix under both projection laws -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "Panel" => (moves L) → Bits n → ℝ

local notation "Full" => ((Fin n → G) × G) → Bits n → ℝ

/-- Density of the matched input relative to the independent input.
At a fixed table its average over the columns need not be one. -/
noncomputable def density (u : Data) (s : K) := PermutationSpan.weight u s + 1

theorem density_pos (u : Data) (s : K) : 0 ≤ density u s :=
  neg_le_iff_add_nonneg.mp (OrbitCover.weight_lower u s)

theorem density_mean (s : K) (f : Data → ℝ) :
    (𝔼 u, density u s * f u) = 𝔼 T, f (T,binarySubsetSum T s) := by
  rw [PermutationSpan.split_mean]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  simp only [density,PermutationSpan.weight,sub_add_cancel,ite_mul,zero_mul]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  field_simp

/-- Sum of the absolute errors under the two laws, before normalizing
the matched law. A single matrix B is used in both terms. -/
noncomputable def cost (F : Full) (u : Data) (B : Panel) :=
  𝔼 p, 𝔼 s, (density (act p u) s + 1) * |F (act p u) s - B p s|

theorem cost_pos (F : Full) (u : Data) (B : Panel) : 0 ≤ cost L F u B := by
  refine Finset.expect_nonneg fun p _ ↦ Finset.expect_nonneg fun s _ ↦ ?_
  exact mul_nonneg (add_nonneg (density_pos _ _) zero_le_one) (abs_nonneg _)

/-- Error with different constant predictions for the two laws. -/
noncomputable def residual (F : Full) (a c : ℝ) (u : Data) :=
  𝔼 p : moves L, 𝔼 s, (density (act p u) s * |a - F (act p u) s| + |F (act p u) s - c|)

theorem residual_mean (F : Full) (a c : ℝ) {ε δ : ℝ}
    (hm : ∀ s, (𝔼 T, |a - F (T,binarySubsetSum T s) s|) ≤ ε)
    (hp : ∀ s, (𝔼 u, |F u s - c|) ≤ δ) :
    (𝔼 u, residual L F a c u) ≤ ε + δ := by
  unfold residual
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun p _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [PermutationSpan.act_mean p (fun u ↦ density u s * |a - F u s| + |F u s - c|),
    Finset.expect_add_distrib,density_mean s (fun u ↦ |a - F u s|)]
  exact add_le_add (hm s) (hp s)

theorem constant_le (F : Full) (a c : ℝ) (u : Data) :
    cost L F u (fun _ _ ↦ a) ≤ residual L F a c u + |a-c| := by
  unfold cost residual
  conv_rhs => rhs; rw [← Finset.expect_const (ι := moves L) Finset.univ_nonempty |a-c|]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun p _ ↦ ?_
  conv_rhs => rhs; rw [← Finset.expect_const (ι := K) Finset.univ_nonempty |a-c|]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [add_one_mul,add_assoc,abs_sub_comm a (F _ _),abs_sub_comm a c]
  exact add_le_add le_rfl (abs_sub_le _ _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitError
