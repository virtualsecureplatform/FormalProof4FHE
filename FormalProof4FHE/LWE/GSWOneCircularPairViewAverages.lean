import FormalProof4FHE.LWE.GSWOneCircularPairMassSecurity

/-! # Bounds on the sum of magnitudes after averaging and translating -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairView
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

open BlockMean (average)

open SweepComparison (Rates)
open scoped Topology

open PairMass (Close)

/-! ## Pointwise budgets under finite weighted sums -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable {a r : ℕ}

local notation "Cost" => SweepComparison.Budget k a r
local notation "Near" => PairMass.Close k a r

variable {I : Type} [Fintype I]

theorem blend {F : I → Y → ℝ} {B : I → ℝ} (hf : ∀ i, Cost (B i) (F i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Cost (∑ i, w i * B i) (fun v ↦ ∑ i, w i * F i v) := by
  choose J hJ V f h hh he using hf
  let _ : ∀ i, Fintype (J i) := hJ
  let g (p : Σ i, J i) (v : Y) := w p.1 * f p.1 p.2 v
  refine ⟨Σ i, J i,inferInstance,fun p ↦ V p.1 p.2,g,?_,?_,?_⟩
  · intro p
    exact ⟨(h p.1 p.2).1,fun S hs v u ↦ congrArg (w p.1 * ·) ((h p.1 p.2).2 S hs v u)⟩
  · intro v
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [g,abs_mul,abs_of_nonneg (hw i),← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hh i v) (hw i)
  funext v
  simp only [Fintype.sum_sigma,he,Finset.sum_apply,Finset.mul_sum,g]

theorem combine {F : I → Y → ℝ} {B δ : I → ℝ}
    (hf : ∀ i, Near (B i) (δ i) (F i)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Near (∑ i, w i * B i) (∑ i, w i * δ i) (fun v ↦ ∑ i, w i * F i v) := by
  choose g hg he using hf
  refine ⟨_,blend k hg w hw,?_⟩
  intro v
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (he i v) (hw i)

theorem average {F : I → Y → ℝ} {B δ : I → ℝ} (hf : ∀ i, Near (B i) (δ i) (F i)) :
    Near (𝔼 i, B i) (𝔼 i, δ i) (fun v ↦ 𝔼 i, F i v) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  exact combine k hf _ (by intro i; positivity)

theorem uniform [Nonempty I] {F : I → Y → ℝ} {B δ : ℝ}
    (hf : ∀ i, Near B δ (F i)) :
    Near B δ (fun v ↦ 𝔼 i, F i v) := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using
    average k (B := fun _ ↦ B) (δ := fun _ ↦ δ) hf

theorem weighted (μ : ProbComp I) {F : I → Y → ℝ} {B δ : ℝ}
    (hf : ∀ i, Near B δ (F i)) :
    Near B δ (fun v ↦ expectation μ (fun i ↦ F i v)) := by
  rw [← expectation_const μ δ,← expectation_const μ B]
  exact combine k (B := fun _ ↦ B) (δ := fun _ ↦ δ) hf (fun i ↦ Pr[= i | μ].toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)

end

/-! ## Translations and the zero experiment -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)

local notation "Rel" => Finset (Pos × Pos)
variable {a r : ℕ}

local notation "Near" => PairMass.Close k a r

theorem mono {F : Y → ℝ} {B B' δ δ' : ℝ} (hf : Near B δ F)
    (hb : B ≤ B') (hd : δ ≤ δ') : Near B' δ' F := by
  obtain ⟨G,⟨J,hJ,V,f,h,hu,he⟩,ha⟩ := hf
  exact ⟨G,⟨J,hJ,V,f,h,fun v ↦ (hu v).trans hb,he⟩,fun v ↦ (ha v).trans hd⟩

theorem move {F : Y → ℝ} {B δ : ℝ} (hf : Near B δ F) (v : Y) :
    Near B δ (fun x ↦ F (v+x)) := by
  obtain ⟨G,⟨J,hJ,V,f,h,hu,rfl⟩,ha⟩ := hf
  refine ⟨_,⟨J,hJ,V,fun i x ↦ f i (v+x),?_,fun x ↦ hu (v+x),rfl⟩,?_⟩
  · intro i
    refine ⟨(h i).1,?_⟩
    intro H hh x u
    simp only [← add_assoc,(h i).2 H hh]
  intro x
  simpa only [Finset.sum_apply] using ha (v+x)

theorem reset {F : Y → ℝ} {B δ : ℝ} (hf : Near B δ F) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    Near (B+1) δ (fun x ↦ F x - b) := by
  obtain ⟨G,⟨J,hJ,V,f,h,hu,rfl⟩,ha⟩ := hf
  let g : J ⊕ Unit → Y → ℝ := Sum.elim f (fun _ _ ↦ -b)
  let V' : J ⊕ Unit → Rel := Sum.elim V (fun _ ↦ ∅)
  refine ⟨_,⟨J ⊕ Unit,inferInstance,V',g,?_,?_,rfl⟩,?_⟩
  · rintro (i|i)
    · exact h i
    exact ⟨by simp [V'],fun _ _ _ _ ↦ rfl⟩
  · intro v
    simpa only [Fintype.sum_sum_type,g,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      abs_neg,abs_of_nonneg hb.1] using add_le_add (hu v) hb.2
  intro v
  simp only [Fintype.sum_sum_type,g,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Pi.add_apply,
    ← sub_eq_add_neg,sub_sub_sub_cancel_right]
  exact ha v

end

end FormalProof4FHE.LWE.GSWOneCircular.PairView
