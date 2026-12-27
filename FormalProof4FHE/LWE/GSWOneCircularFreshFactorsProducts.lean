import FormalProof4FHE.LWE.GSWOneCircularInternalRecordsSecurity

/-! # Disjoint groups of matrix columns in the actual fresh observation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshFactors
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open NativePublic (run)
open NativeSpread (finite_swap)
open Affine.Digits.Splice (select)
open NativeAux (mask_select noise_select select_shift mixedMask)
open FreeColumns (trial at_col)
open TFHE.NoiseBounds

/-! ## Tests on disjoint groups of complete mask and response columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Finset (Fin (count k))
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Test" => HelperEntropy.Observation k → ℝ
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)
local notation "expansion" d:arg => 8 * ((2:ℝ)^scale k)^d

def Same (I : Cols) (X Z : Obs) :=
  ∀ c ∈ I, X.2 c = Z.2 c ∧ ∀ i, X.1 i c = Z.1 i c

def Uses (I : Cols) (F : Test) :=
  ∀ X Z, Same k I X Z → F X = F Z

noncomputable def draw (s : Ks) (v : Y) (F : Test) :=
  𝔼 A : Mask, expectation Tape (fun e ↦ F (A,binaryEmbed s ᵥ* A + e + v))

theorem ordinary (s : Ks) (v : Y) (F : Raw) :
    draw k s v (ac F) = mid s (0,v) F := by
  rw [FreeColumns.formula]
  simp only [draw,← finite_swap,IntervalBits.mass,IntervalBits.frame,← add_assoc,add_right_comm _ _ v]

theorem partial_law (I : Cols) (s : Ks) (v : Y) (F : Raw) (hf : Uses k I (ac F)) :
    draw k s v (ac F) = trial k I s v F := by
  rw [draw,← finite_swap,trial]
  unfold expectation
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (_ * ·) (Finset.expect_congr rfl ?_)
  intro A _
  refine Eq.trans (Finset.expect_const (s := (Finset.univ : Finset Y))
    Finset.univ_nonempty _).symm (Finset.expect_congr rfl ?_)
  intro x _
  apply hf
  intro c hc
  constructor
  · simp only [at_col,ite_eq_left hc,add_assoc,add_comm v]
  exact fun _ ↦ rfl

theorem square (hk : 1 ≤ k) (I : Cols) (F : Raw) (V : phaseOf) (hf : Uses k I (ac F)) :
    (∑ s, (draw k s (V s) (ac F) - idealScore F)^2) ≤ (expansion I.card) * idealScore F := by
  simp only [partial_law k I _ _ F hf]
  refine (ColumnEnergy.centered k hk I F V).trans_eq ?_
  ring

end

/-! ## Independence of the complete columns at a fixed secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Finset (Fin (count k))
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Test" => HelperEntropy.Observation k → ℝ
local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "merge" => Affine.Digits.Splice.select k

def Split (E : (Test) → ℝ) :=
  ∀ (h : Col → Bool) (F : Test), E (fun X ↦ E (fun Z ↦ F (merge h Z X))) = E F

theorem fair_split : Split k (fun F ↦ 𝔼 X, F X) := by
  intro h F
  let e := fun p : (Obs) × (Obs) ↦ (merge h p.2 p.1,merge h p.1 p.2)
  have he : Function.Involutive e := by
    intro p
    ext <;> simp only [e,Affine.Digits.Splice.select,Matrix.of_apply] <;> split <;> rfl
  have ht := Fintype.expect_equiv (Equiv.ofBijective e he.bijective)
    (fun p ↦ F (merge h p.2 p.1)) (fun p ↦ F p.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at ht
  simpa only [Finset.expect_const Finset.univ_nonempty] using ht

theorem fresh_split (s : Ks) (v : Y) : Split k (draw k s v) := by
  intro h F
  have hv : NativeAux.mix k h v v = v := by ext; simp [NativeAux.mix]
  simp only [draw,select_shift,hv]
  let f := fun (A : Mask) (e : Y) ↦ F (A,binaryEmbed s ᵥ* A + e + v)
  refine Eq.trans ?_ (mask_select k h (fun A ↦ expectation Tape (f A)))
  apply Finset.expect_congr rfl
  intro A _
  rw [finite_swap]
  apply Finset.expect_congr rfl
  intro B _
  exact noise_select k h (f (mixedMask k h B A))

theorem apart {I J : Cols} (hi : Disjoint I J) {F G : Test} (hf : Uses k I F)
    (hg : Uses k J G) (X Z : Obs) :
    let U := merge (fun c ↦ decide (c ∈ I)) Z X
    F U * G U = F Z * G X := by
  intro U
  apply congrArg₂ (· * ·)
  · apply hf
    intro c hc
    simp [U,Affine.Digits.Splice.select,hc]
  apply hg
  intro c hc
  have ht : c ∉ I := fun hd ↦ Finset.disjoint_left.mp hi hd hc
  simp [U,Affine.Digits.Splice.select,ht]

def Scales (E : (Test) → ℝ) :=
  ∀ (a : ℝ) (F : Test), E (fun X ↦ a * F X) = a * E F

theorem uniform_scales : Scales k (fun F ↦ 𝔼 X, F X) := by
  intro a F
  rw [Finset.mul_expect]

theorem draw_scales (s : Ks) (v : Y) : Scales k (draw k s v) := by
  intro a F
  simp only [draw,expectation,Finset.mul_expect,Finset.mul_sum]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem factor {E : (Test) → ℝ} (he : Split k E) (ht : Scales k E)
    {I J : Cols} (hi : Disjoint I J) {F G : Test} (hf : Uses k I F) (hg : Uses k J G) :
    E (fun X ↦ F X * G X) = E F * E G := by
  rw [← he (fun c ↦ decide (c ∈ I))]
  have hw (X : Obs) :
      E (fun Z ↦ F (merge (fun c ↦ decide (c ∈ I)) Z X) *
        G (merge (fun c ↦ decide (c ∈ I)) Z X)) = E F * G X := by
    have hm (Z : Obs) := (apart k hi hf hg X Z).trans (mul_comm _ _)
    simp only [hm]
    exact (ht (G X) F).trans (mul_comm _ _)
  simp only [hw]
  exact ht _ _

end

/-! ## Factorization for any finite family of groups -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Test" => HelperEntropy.Observation k → ℝ

variable {ι : Type}
local notation "groups" => ι → Finset (Fin (count k))
local notation "forms" => ι → HelperEntropy.Observation k → ℝ

def Separate (I : groups) := ∀ i j, i ≠ j → Disjoint (I i) (I j)

theorem uses_prod {I : groups} {F : forms} (hf : ∀ i, Uses k (I i) (F i)) (U : Finset ι) :
    Uses k (U.biUnion I) (fun X ↦ ∏ i ∈ U, F i X) := by
  intro X Z hx
  apply Finset.prod_congr rfl
  intro i hi
  apply hf
  exact fun c hc ↦ hx c (Finset.mem_biUnion.mpr ⟨i,hi,hc⟩)

theorem separate_prod {I : groups} (hi : Separate k I) (U : Finset ι) (i : ι) (hn : i ∉ U) :
    Disjoint (I i) (U.biUnion I) := by
  apply Finset.disjoint_left.mpr
  intro c hc ht
  obtain ⟨j,hj,hc'⟩ := Finset.mem_biUnion.mp ht
  have h : i ≠ j := fun he ↦ hn (he.symm ▸ hj)
  exact Finset.disjoint_left.mp (hi i j h) hc hc'

theorem factor_prod {E : (Test) → ℝ} (he : Split k E) (hs : Scales k E)
    (hc : E (fun _ ↦ 1) = 1) {I : groups} (hi : Separate k I) {F : forms}
    (hf : ∀ i, Uses k (I i) (F i)) (U : Finset ι) :
    E (fun X ↦ ∏ i ∈ U, F i X) = ∏ i ∈ U, E (F i) := by
  induction U using Finset.induction_on with
  | empty => simp [hc]
  | @insert i U hn ih =>
    simp only [Finset.prod_insert hn]
    rw [factor k he hs (separate_prod k hi U i hn) (hf i) (uses_prod k hf U),ih]

variable [Fintype ι]

theorem fixed_product (s : Ks) (v : Y) {I : groups} (hi : Separate k I) {F : forms}
    (hf : ∀ i, Uses k (I i) (F i)) :
    draw k s v (fun X ↦ ∏ i, F i X) = ∏ i, draw k s v (F i) :=
  factor_prod k (fresh_split k s v) (draw_scales k s v)
    (by simp [draw,expectation_const]) hi hf Finset.univ

theorem fair_product {I : groups} (hi : Separate k I) {F : forms}
    (hf : ∀ i, Uses k (I i) (F i)) :
    (𝔼 X, ∏ i, F i X) = ∏ i, 𝔼 X, F i X :=
  factor_prod k (fair_split k) (uniform_scales k)
    (Finset.expect_const Finset.univ_nonempty _) hi hf Finset.univ

theorem positive (s : Ks) (v : Y) (F : Test) (hf : ∀ X, 0 ≤ F X) :
    0 ≤ draw k s v F :=
  Finset.expect_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hf _)

theorem linear (s : Ks) (v : Y) (F : forms) :
    draw k s v (fun X ↦ ∑ i, F i X) = ∑ i, draw k s v (F i) := by
  unfold draw expectation
  simp only [Finset.mul_sum]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.sum_comm

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshFactors
