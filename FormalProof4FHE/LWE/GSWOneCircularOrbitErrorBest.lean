import FormalProof4FHE.LWE.GSWOneCircularOrbitErrorRelabel

/-! # Optimal joint error under the matched and independent laws -/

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

/-! ## A lower bound in terms of the signed projection gap -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "Panel" => (moves L) → Bits n → ℝ

local notation "Full" => ((Fin n → G) × G) → Bits n → ℝ

theorem point (a c v w x : ℝ) (hw : -1 ≤ w) :
    |a-c + w*a - w*x| ≤ (w+1)*|a-v| + |v-c| + (w+1+1)*|v-x| := by
  have hn : 0 ≤ w+1 := by linarith
  have ht : |w| ≤ w+1+1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show a-c + w*a - w*x = (w+1)*(a-v) + (v-c) + w*(v-x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_of_nonneg hn]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem lower (u : Data) (F : Full) (a c : ℝ) (A : Panel) :
    |a-c| ≤ residual L F a c u + cost L F u A +
      |gap L u (fun _ _ ↦ a)| + |gap L u A| := by
  have hh : |a-c + gap L u (fun _ _ ↦ a) - gap L u A| ≤
      residual L F a c u + cost L F u A := by
    unfold OrbitCover.gap PermutationSpan.bias cost residual
    conv_lhs => arg 1; lhs; lhs
                rw [← Finset.expect_const (ι := moves L) Finset.univ_nonempty (a-c)]
    rw [← Finset.expect_add_distrib,← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun p _ ↦ ?_)
    conv_lhs => arg 1; lhs; lhs; rw [← Finset.expect_const (ι := K) Finset.univ_nonempty (a-c)]
    rw [← Finset.expect_add_distrib,← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦
      point _ _ _ _ _ (OrbitCover.weight_lower (act p u) s))
  generalize gap L u (fun _ _ ↦ a) = x at *
  generalize gap L u A = y at *
  apply abs_le.mpr
  constructor <;> linarith only [neg_le_abs x,le_abs_self x,neg_le_abs y,le_abs_self y,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

theorem constant {r : ℕ} (hr : 0 < r) (a : ℝ) (ha : |a| ≤ 1) :
    Approx (fun (_ : moves L) (_ : K) ↦ a) r 0 := by
  apply NativeProtocol.rank_approx _ (fun _ _ ↦ ha)
  have hh := NativeProtocol.protocol_rank
    (Mask.Protocol.leaf (fun _ : moves L ↦ a) (fun _ : K ↦ (1:ℝ)))
  simpa only [mul_one] using hh.trans hr

end

/-! ## Choosing a separate approximant on every permutation orbit -/

section

variable {n b : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "N" => (Fintype.card (Bits n):ℝ)
local notation "C" => (Fintype.card G:ℝ)
local notation "Panel" => (moves L) → Bits n → ℝ
local notation "family" => ((Fin n → G) × G) → (moves L) → Bits n → ℝ

local notation "Full" => ((Fin n → G) × G) → Bits n → ℝ

def choices (F : Full) (r : ℕ) (u : Data) : Set ℝ :=
  {v | ∃ A : Panel, Approx A r 0 ∧ cost L F u A = v}

/-- The best joint absolute error at a fixed matrix and target.
The infimum includes arbitrary finite shared randomness. -/
noncomputable def best (F : Full) (r : ℕ) (u : Data) :=
  sInf (choices L F r u)

theorem present (F : Full) {r : ℕ} (hr : 0 < r) (u : Data) :
    (choices L F r u).Nonempty :=
  ⟨_,_,constant L hr 0 (by simp),rfl⟩

theorem bounded (F : Full) (r : ℕ) (u : Data) :
    0 ∈ lowerBounds (choices L F r u) := by
  rintro _ ⟨A,_,rfl⟩
  exact cost_pos L F u A

theorem best_pos (F : Full) {r : ℕ} (hr : 0 < r) (u : Data) :
    0 ≤ best L F r u :=
  le_csInf (present L F hr u) (bounded L F r u)

theorem best_le (F : Full) {r : ℕ} (u : Data) (B : Panel) (h : Approx B r 0) :
    best L F r u ≤ cost L F u B :=
  csInf_le ⟨_,bounded L F r u⟩ ⟨B,h,rfl⟩

theorem attain (F : Full) {r : ℕ} (hr : 0 < r) (u : Data) {τ : ℝ} (ht : 0 < τ) :
    ∃ B : Panel, Approx B r 0 ∧ cost L F u B ≤ best L F r u + τ := by
  obtain ⟨v,⟨B,hB,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (present L F hr u)
    (lt_add_of_pos_right (best L F r u) ht)
  exact ⟨B,hB,hv.le⟩

theorem small (B : family) {r : ℕ} (h : ∀ u, Approx (B u) r 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr : Fintype.card (Code L) * C * r ≤ N*τ^2) :
    (𝔼 u, |gap L u (B u)|) ≤ τ := by
  choose A ha he using fun u ↦ OrbitCover.choose_one L u (B u) (h u)
  simp only [mul_zero,add_zero] at he
  refine (Finset.expect_le_expect fun u _ ↦ he u).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hτ
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [sq_abs]
  refine (OrbitCover.mean_square L A ha).trans ?_
  rw [div_le_iff₀ (by positivity),mul_comm (τ^2)]
  exact hr

end

/-! ## The optimal mean absolute error concentrates around the distance between the centers -/

section

variable {n b : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Data" => (Fin n → G) × G

variable (L : Fin n → Fin b)
local notation "N" => (Fintype.card (Bits n):ℝ)
local notation "C" => (Fintype.card G:ℝ)

local notation "Full" => ((Fin n → G) × G) → Bits n → ℝ

theorem compare (F : Full) (a c : ℝ) (ha : |a| ≤ 1)
    {r : ℕ} (hr : 0 < r) {ε δ τ : ℝ} (hτ : 0 ≤ τ)
    (hb : Fintype.card (Code L) * C * r ≤ N*τ^2)
    (hm : ∀ s, (𝔼 T, |a - F (T,binarySubsetSum T s) s|) ≤ ε)
    (hp : ∀ s, (𝔼 u, |F u s - c|) ≤ δ) :
    (𝔼 u, |best L F r u - (|a-c|)|) ≤ (ε + δ) + τ + τ := by
  apply le_of_forall_pos_le_add
  intro η hη
  choose A hA he using fun u ↦ attain L F hr u hη
  let B := fun (_ : Data) (_ : moves L) (_ : K) ↦ a
  have hB (u) : Approx (B u) r 0 := constant L hr a ha
  have h₁ := residual_mean L F a c hm hp
  have h₂ := small L B hB hτ hb
  have h₃ := small L A hA hτ hb
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) (le_refl η))
  conv_rhs => rhs; rw [← Finset.expect_const (ι := Data) Finset.univ_nonempty η]
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun u _ ↦ abs_le.mpr ⟨?_,?_⟩
  · have hb' := lower L u F a c (A u)
    change |a-c| ≤ residual L F a c u + cost L F u (A u) +
      |gap L u (B u)| + |gap L u (A u)| at hb'
    linarith only [hb',he u]
  · have hu := (best_le L F u (B u) (hB u)).trans (constant_le L F a c u)
    linarith only [hu,abs_nonneg (gap L u (A u)),abs_nonneg (gap L u (B u)),hη]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitError
