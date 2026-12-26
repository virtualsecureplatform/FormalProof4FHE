import FormalProof4FHE.LWE.GSWOneCircularPermutationSpanRank

/-! # Average rank under permutations for the stored key -/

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

/-! ## An arbitrary independent offset on the projected sum -/

section

variable {n b : ℕ}
local notation "labels" => Fin n → Fin b

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "Data" => (Fin n → G) × G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

local notation "C" => (Fintype.card G:ℝ)
local notation "N" => (Fintype.card (Bits n):ℝ)

def shifted (J : Test) (a : G) (u : Data) := J u.1 (u.2 + a)

omit [AddCommGroup G] in
theorem add_target_aux (f : (Rows) → G → ℝ) (p : Equiv.Perm G) :
    (𝔼 u : Data, f u.1 (p u.2)) = 𝔼 u : Data, f u.1 u.2 := by
  let e := (Equiv.refl (Fin n → G)).prodCongr p
  refine Fintype.expect_equiv e _ _ ?_
  intro u
  rfl

theorem shift_rank (L : labels) (J : Test) (a : G) :
    (𝔼 u, ((orbit L (shifted J a) u).rank:ℝ)) =
      𝔼 u, ((orbit L (shifted J 0) u).rank:ℝ) := by
  let f (T : Rows) (z : G) := ((Matrix.of fun e : moves L ↦ J (T ∘ e.val) z).rank:ℝ)
  simpa only [orbit,shifted,act,add_zero] using!
    add_target_aux f (Equiv.addRight a)

theorem shift_mean (J : Test) (a : G) :
    (𝔼 u, bias u (shifted J a u)) =
      (𝔼 s, 𝔼 T, J T (binarySubsetSum T s + a) s) - 𝔼 s, independentMean J s := by
  unfold bias
  rw [Finset.expect_comm,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [weight_pair (fun u ↦ shifted J a u s),NativeHints.deviation,independentMean]
  simp only [shifted]
  congr 1
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl

theorem contrast_eq (D : G → G) (J : Test) :
    contrast D J = 𝔼 r, 𝔼 u, bias u (shifted J (D r) u) := by
  simp only [contrast,correlated,shift_mean,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]
  congr 1
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.expect_comm]

noncomputable def rankMean (L : labels) (J : Test) :=
  𝔼 u, ((orbit L (shifted J 0) u).rank:ℝ)

theorem compare (L : labels) (D : G → G) (J : Test) (hj : ∀ T z s, |J T z s| ≤ 1) :
    contrast D J ^ 2 ≤ Fintype.card (Code L) * C * (rankMean L J / N) := by
  rw [contrast_eq]
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  refine Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_expect_le _ _) 2).trans ?_
  have hh := average_rank L (shifted J (D r)) (fun u s ↦ hj _ _ _)
  rw [shift_rank] at hh
  exact hh

theorem bounded (L : labels) (D : G → G) (J : Test) (hj : ∀ T z s, |J T z s| ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hr : Fintype.card (Code L) * C * rankMean L J ≤ N*c^2) :
    |contrast D J| ≤ c := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hc
  rw [sq_abs]
  refine (compare L D J hj).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (c^2)]
  exact hr

end

/-! ## An average rank condition for the full response under binary LWE -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionSize (low)
open OrientationResidual (residual)
open WalshBand (contrast)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "H" => OrientationBudget.rounds d k
local notation "g" => ProjectionSize.length d k
local notation "Half" => (1/2:ℝ)^k
local notation "Row" => Fin (dimension k) → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Table" => (Row) → (im) → Bits (dimension k) → ℝ

/-- The factor 2^(2k) budgets a final error of 2^(−k).
The partition can depend on the observer and the dimension. -/
def Fits (J : Table) :=
  ∃ (b : ℕ) (L : Fin N → Fin b),
    Fintype.card (Code L) * rankMean L J * (2:ℝ)^(g+2*k) ≤ (2:ℝ)^N

theorem compare_native (J : Table) (hj : ∀ T z s, |J T z s| ≤ 1) (hr : Fits k d J)
    (D : (im) → im) : |contrast D J| ≤ Half := by
  obtain ⟨b,L,hl⟩ := hr
  refine bounded L D J hj (by positivity) ?_
  rw [ProjectionSize.card,Nat.cast_pow,Nat.cast_ofNat,show Fintype.card (Bits N) = 2^N by
    simp [Bits],Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm k 2,one_div,inv_pow,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [pow_add] at hl
  apply le_trans (le_of_eq ?_) hl
  ring

theorem finite (hk : scaleOK) (F : Family) (hr : Fits k d (response k d hk F)) :
    residual k d F ≤ Half := by
  rw [OrientationResidual.residual,dite_eq_left hk,ProjectionCells.dependent_eq,
    ProjectionCells.separate_eq]
  exact compare_native k d _ (PivotSpectrum.bound k d hk F) hr (low k d H)

theorem by_response (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, ∀ (hi : atRoot i ≤ i),
      Fits i d (response i d hi (restored i (f i)))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply (OrientationResidual.test_iff d hd hl P f hf).mpr
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.smaller,hs] with i hi ht
  exact ENNReal.ofReal_le_ofReal (finite i d hi _ (ht hi))

end

end FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
