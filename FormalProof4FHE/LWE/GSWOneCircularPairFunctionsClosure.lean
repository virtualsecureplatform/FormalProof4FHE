import FormalProof4FHE.LWE.GSWOneCircularPairDegreeSecurity

/-! # Translation and averaging of arbitrary sums on pair supports -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairFunctions
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

open BlockMean (Coins profile)
open PairPacking (Supported Packing)

open BlockSweep (Approximates Expansion sweep)
open PairPacking (Name)

open PairPacking (Meets)

/-! ## Combining expansions on different supports -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)

local notation "Rel" => Finset (Pos × Pos)
variable {a r : ℕ}

theorem atom {F : Y → ℝ} {V : Rel} (hv : V.card ≤ r) (hf : Supported k a V F) :
    Expansion k a r F :=
  ⟨Unit,inferInstance,fun _ ↦ V,fun _ ↦ F,fun _ ↦ ⟨hv,hf⟩,by simp⟩

theorem constant (a r : ℕ) (b : ℝ) : Expansion k a r (fun _ ↦ b) :=
  atom k (V := ∅) (by simp) (fun _ _ _ _ ↦ rfl)

theorem translate {F : Y → ℝ} (hf : Expansion k a r F) (v : Y) (b : ℝ) :
    Expansion k a r (fun x ↦ b * F (v+x)) := by
  obtain ⟨J,hJ,V,f,h,rfl⟩ := hf
  refine ⟨J,hJ,V,fun i x ↦ b * f i (v+x),fun i ↦ ⟨(h i).1,?_⟩,?_⟩
  · intro H hh x u
    simp only [← add_assoc,(h i).2 H hh]
  funext x
  simp only [Finset.sum_apply,Finset.mul_sum]

theorem sum {I : Type} [Fintype I] {F : I → Y → ℝ} (hf : ∀ i, Expansion k a r (F i)) :
    Expansion k a r (fun x ↦ ∑ i, F i x) := by
  choose J hJ V f h hh using hf
  let _ : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i,inferInstance,fun p ↦ V p.1 p.2,fun p ↦ f p.1 p.2,
    fun p ↦ h p.1 p.2,?_⟩
  funext x
  simp only [Fintype.sum_sigma,hh,Finset.sum_apply]

theorem plus {F G : Y → ℝ} (hf : Expansion k a r F) (hg : Expansion k a r G) :
    Expansion k a r (fun v ↦ F v + G v) := by
  let B : Bool → Y → ℝ := fun b ↦ if b then F else G
  have hb : ∀ b, Expansion k a r (B b) := by rintro (_|_) <;> [exact hg;exact hf]
  simpa only [B,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] using sum k hb

theorem scale {F : Y → ℝ} (hf : Expansion k a r F) (b : ℝ) :
    Expansion k a r (fun x ↦ b * F x) := by
  simpa only [zero_add] using translate k hf 0 b

end

/-! ## Average approximation error with supports chosen after the masks -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable {a r : ℕ}

theorem move {F : Y → ℝ} {δ : ℝ} (hf : Approximates k a r δ F) (v : Y) :
    Approximates k a r δ (fun x ↦ F (v+x)) := by
  obtain ⟨G,hg,he⟩ := hf
  exact ⟨_,by simpa only [one_mul] using translate k hg v 1,fun x ↦ he _⟩

theorem reset {F : Y → ℝ} {δ : ℝ} (hf : Approximates k a r δ F) (b : ℝ) :
    Approximates k a r δ (fun x ↦ F x - b) := by
  obtain ⟨G,hg,he⟩ := hf
  refine ⟨_,plus k hg (constant k a r (-b)),?_⟩
  intro v
  simpa only [← sub_eq_add_neg,sub_sub_sub_cancel_right] using he v

variable {I : Type} [Fintype I]

theorem blend {F : I → Y → ℝ} {δ : I → ℝ} (hf : ∀ i, Approximates k a r (δ i) (F i))
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    Approximates k a r (∑ i, b i * δ i) (fun v ↦ ∑ i, b i * F i v) := by
  choose g hg he using hf
  refine ⟨_,sum k (fun i ↦ scale k (hg i) (b i)),?_⟩
  intro v
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (hb i)]
  exact mul_le_mul_of_nonneg_left (he i v) (hb i)

theorem average {F : I → Y → ℝ} {δ : I → ℝ} (hf : ∀ i, Approximates k a r (δ i) (F i)) :
    Approximates k a r (𝔼 i, δ i) (fun v ↦ 𝔼 i, F i v) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  exact blend k hf _ (by intro i; positivity)

theorem uniform [Nonempty I] {F : I → Y → ℝ} {δ : ℝ}
    (hf : ∀ i, Approximates k a r δ (F i)) :
    Approximates k a r δ (fun v ↦ 𝔼 i, F i v) := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using
    average k (δ := fun _ ↦ δ) hf

theorem weighted (μ : ProbComp I) {F : I → Y → ℝ} {δ : ℝ}
    (hf : ∀ i, Approximates k a r δ (F i)) :
    Approximates k a r δ (fun v ↦ expectation μ (fun i ↦ F i v)) := by
  have h := blend k (δ := fun _ ↦ δ) hf (fun i ↦ Pr[= i | μ].toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)
  rw [← expectation_const μ δ]
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.PairFunctions
