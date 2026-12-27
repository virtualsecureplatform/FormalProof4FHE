import FormalProof4FHE.LWE.GSWOneCircularCliqueTestsComparison

/-! # Approximating the effect of a perturbation by products of indicators -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CliqueTests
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
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)
open SparseClique (supports shift profile leaf changeGap few tokens)
open CliqueRange (depth)
open Interaction (Groups)

/-! ## Approximating each response by products of inclusion indicators -/

section
variable {n : ℕ}
open Interaction (monomialAt coeff high mass)
open Polynomial

noncomputable def low (r : ℕ) (c : Groups n → ℝ) (U : Groups n) :=
  ∑ V ∈ Finset.univ.filter (fun V : Groups n ↦ V.card < r), c V * monomialAt V U

noncomputable def poly (r : ℕ) (c : Groups n → ℝ) :=
  ∑ V ∈ Finset.univ.filter (fun V : Groups n ↦ V.card < r),
    C (c V) * (Interaction.basis V).comp (C 2 * X)

theorem degree (r : ℕ) (c : Groups n → ℝ) (hr : 0 < r) : (poly r c).natDegree < r := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := r-1) ?_) (by omega)
  intro V hv
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp]
  have hb : (C (2:ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X.le
  have hc := (Finset.mem_filter.mp hv).2
  exact (Nat.mul_le_mul (Interaction.degree_basis _) hb).trans (by omega)

theorem eval (r : ℕ) (c : Groups n → ℝ) (j : ℕ) (hj : 2*j ≤ n) :
    (poly r c).eval (j : ℝ) = Interaction.mean (low r c) (2*j) := by
  simp only [poly,eval_finsetSum,eval_C_mul,eval_comp,eval_X]
  have he : 2*(j:ℝ) = (↑(2*j) : ℝ) := by push_cast; rfl
  simp_rw [he,Interaction.eval_basis _ _ hj]
  unfold Interaction.mean low
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_div,← Finset.mul_sum,mul_div_assoc]

theorem remainder (r : ℕ) (F : Groups n → ℝ) (j : ℕ) :
    Interaction.mean F j - Interaction.mean (low r (coeff F)) j =
      Interaction.mean (high r F) j := by
  unfold Interaction.mean
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  rw [sub_eq_iff_eq_add]
  unfold high low
  have he := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun V : Groups n ↦ r ≤ V.card) (fun V ↦ coeff F V * monomialAt V U)
  simp only [not_le] at he
  exact (Interaction.expand F U).trans he.symm

theorem expansion {r b : ℕ} (hr : 0 < r) (hb : 2*b ≤ n) (F c : Groups n → ℝ)
    (δ : ℝ) (he : ∀ j ≤ b,
      (𝔼 U ∈ supports n (2*j), |F U - low r c U|) ≤ δ) :
    Fit r b (fun j ↦ 𝔼 U ∈ supports n (2*j), F U) δ := by
  refine ⟨poly r c,degree _ _ hr,fun j hj ↦ ?_⟩
  have hu : 2*j ≤ n := by omega
  rw [eval r c j hu]
  have hi : Interaction.mean (low r c) (2*j) = 𝔼 U ∈ supports n (2*j), low r c U := by
    rw [Interaction.mean,Finset.expect_eq_sum_div_card,SparseClique.size]
    rfl
  rw [hi,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (he j hj)

theorem tail {r b : ℕ} (hr : 0 < r) (hb : 4*b ≤ n) (F : Groups n → ℝ) :
    Fit r b (fun j ↦ 𝔼 U ∈ supports n (2*j), F U) (mass r F * (1/2:ℝ)^r) := by
  refine ⟨poly r (coeff F),degree _ _ hr,fun j hj ↦ ?_⟩
  have hi : (𝔼 U ∈ supports n (2*j), F U) = Interaction.mean F (2*j) := by
    rw [Interaction.mean,Finset.expect_eq_sum_div_card,SparseClique.size]
    rfl
  dsimp only
  rw [eval r _ j (by omega),hi,remainder]
  exact Interaction.high_le _ _ _ (by omega)

end

/-! ## A sufficient average bound on interactions of order at least the interpolation degree -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "offer" => ViewObserver k
local notation "Bags" => supports (dimension k)

local notation "Obs" => HelperEntropy.Observation k
local notation "limit" => FreshSphere.radius k * CliqueRange.depth k^2

local notation "Take" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Loss" => Bits (dimension k) → HelperEntropy.Observation k → ℝ

def Covered (D : offer) (a : Take) (δ : Loss) :=
  ∀ s X, ∃ c : Rows → ℝ, ∀ j ≤ limit,
    (𝔼 U ∈ Bags (2*j), |value k D (a s) X U - low (depth k) c U|) ≤ δ s X

theorem reads (D : offer) (a : Take) (δ : Loss)
    (hk : 2 ≤ k) (hc : Covered k D a δ) : Reads k D a δ := by
  have hh := CliqueRange.fits k
  intro s X
  obtain ⟨c,ht⟩ := hc s X
  exact expansion (CliqueRange.large k hk) (by omega) _ c _ ht

noncomputable def interaction (D : offer) (a : Take) (s : Ks) (X : Obs) :=
  Interaction.mass (depth k) (value k D (a s) X)

theorem reads_tail (D : offer) (a : Take) (hk : 2 ≤ k) :
    Reads k D a (fun s X ↦ interaction k D a s X * (1/2:ℝ)^depth k) := by
  have hh := CliqueRange.fits k
  intro s X
  exact tail (CliqueRange.large k hk) (by omega) _

theorem cost (δ : Loss) (c : ℝ) :
    bill k (fun s X ↦ δ s X * c) = bill k δ * c := by
  simp only [bill,expectation,← mul_assoc,← Finset.sum_mul,Finset.expect_mul]

end

theorem by_cover (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (a : Plan) (δ : Errors)
    (he : negligible (fun i ↦ ENNReal.ofReal (bill i (δ i))))
    (ha : ∀ᶠ i in atTop, Covered i (D i) (a i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (absolute i (D i))) := by
  refine conditional hl P D hD a δ he ?_
  filter_upwards [ha,eventually_ge_atTop 2] with i hi hk
  exact reads i _ _ _ hk hi

theorem by_mass (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (a : Plan)
    (he : ∀ᶠ i in atTop, bill i (interaction i (D i) (a i)) ≤ (2:ℝ)^(depth i - i)) :
    negligible (fun i ↦ ENNReal.ofReal (absolute i (D i))) := by
  refine conditional hl P D hD a
    (fun i s X ↦ interaction i (D i) (a i) s X * (1/2:ℝ)^depth i) ?_ ?_
  · refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
    filter_upwards [he,eventually_ge_atTop 7] with i hi hk
    have hh : i ≤ depth i := by
      unfold depth
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
    apply ENNReal.ofReal_le_ofReal
    rw [cost]
    refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hh,pow_add]
    rw [← mul_assoc,← mul_pow,show (2:ℝ) * (1/2) = 1 by norm_num,one_pow,one_mul]
  filter_upwards [eventually_ge_atTop 2] with i hi
  exact reads_tail i _ _ hi

end FormalProof4FHE.LWE.GSWOneCircular.CliqueTests
