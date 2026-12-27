import FormalProof4FHE.LWE.GSWOneCircularIntervalLiftBounds

/-! # Stored interval samples for secret classes at smaller LWE dimensions -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalLift
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Security for classes of binary secrets at every fixed depth -/

section

variable (t k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => idx t k
local notation "U" => (2^(width k - width (idx t k)) : ℕ)
local notation "B" => radius (idx t k)
local notation "V" => modulus (idx t k)
local notation "W" => width k
local notation "w" => width (idx t k)
local notation "ok" => idx t k ≤ k
local notation "Inputs" => batch (modulus k) (dimension k) (count k) (width k)
local notation "K" => Bits (dimension k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k) → Bool
local notation "χ" => IntervalCover.noise k

theorem finite {r : ℕ} {I : Type} [Fintype I] [Nonempty I] (X : I → K)
    {P : Polynomial ℕ} (hk : ok) {F : Test} (hf : Builds Inputs {F} (P.eval k))
    {δ : ℝ} (he : 0 ≤ δ)
    (hd : SmallCost V r M w (work N r M w W (P.eval k)) (medium J) δ) :
    (𝔼 i, NativeSpread.cost χ F (binaryEmbed (X i))) ≤ fee t k δ + NativeSpread.charge X r δ := by
  have hw : W-w+w = W := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)
  have hx : Builds (batch (modulus k) N M (W-w+w)) {F} (P.eval k) := by rwa [hw]
  have hm : SmallCost V r M w (work N r M w (W-w+w) (P.eval k)) (medium J) δ := by rwa [hw]
  have ht := NativeLift.finite X (show U = 2^(W-w) from rfl) (show V = 2^w by unfold modulus; rfl)
    (split_modulus t k hk) hx r (radiusAt k) (retries k) B (medium J)
    (NativeExtend.medium_bound J) he hm
  rw [← add_assoc] at ht
  exact ht

theorem batches (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P J' : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L → I → Bits (dimension i)), (𝔼 l, price (X l) (dims (idx (t+1) i))) ≤ J'.eval i →
      ∀ F : L → HelperEntropy.Observation i → Bool,
        (∀ l, Builds (HelperEntropy.signals i) {F l} (P.eval i)) →
        (𝔼 l, 𝔼 a, NativeSpread.cost (IntervalCover.noise i) (F l) (binaryEmbed (X l a))) ≤ ε i := by
  obtain ⟨δ,hδ,hs,h⟩ := binary_cost t dims hd hl P
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 1944)
  refine ⟨_,negligible_ofReal_add (fee_small (t+1) hs) (cap_small c J' hδ hs),?_⟩
  filter_upwards [h,below (t+1),below_root t,eventually_ge_atTop 9] with i hi ht hb hu
  intro L I _ _ _ _ X hx F hf
  refine (Finset.expect_le_expect fun l _ ↦
    finite (t+1) i (P := P) (X l) ht (hf l) (hδ i) hi).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (mean_charge i (J' := J') ((hd _).trans (dim_le t i hb)) X hu hc hx (hδ i))

end

/-! ## Stored interval samples with a translation chosen by the label -/

section

variable (t k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => idx t k
local notation "D" => dimension (idx t k)
local notation "Inputs" => batch (modulus k) (dimension k) (count k) (width k)
local notation "K" => Bits (dimension k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k) → Bool
local notation "χ" => IntervalCover.noise k
local notation "Obs" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "wire" => StoredParity.Circuit.wires k

local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

def translated (s : K) (z : Obs) : ProbComp (View k) :=
  (fun X ↦ save (X+z)) <$> Tangent.Twin.fixed χ M s

theorem query (f : ViewObserver k) (z : Obs) (s : K) :
    score (Tangent.Twin.fixed χ M s) (NativeResize.query k f z) = score (translated k s z) f := by
  unfold NativeResize.query
  simp only [score,translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind]

theorem pure_cost (f : View k → Bool) (z : Obs) (s : K) :
    |score (translated k s z) (fun u ↦ pure (f u)) -
      score idealView (fun u ↦ pure (f u))| =
      NativeSpread.cost χ (NativeHints.read k f z) (binaryEmbed s) := by
  rw [NativeHints.read_uniform k f z,HelperEntropy.uniform_eq,NativePad.avg_prod]
  simp only [score,translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,Amplify.pure_flag,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

theorem fix_label {I : Type} [Fintype I] (P : Polynomial ℕ) (X : I → K)
    (D' : ViewObserver k) (h : Mixture wire D' (P.eval k)) (z : Obs) :
    ∃ f : Test, Builds Inputs {f} ((queryPoly P).eval k) ∧
      (𝔼 a, |score (translated k (X a) z) D' - score idealView D'|) ≤
        𝔼 a, NativeSpread.cost χ f (binaryEmbed (X a)) := by
  obtain ⟨g,hg,hh⟩ := NativeHints.for_class D' h (fun a ↦ translated k (X a) z)
    (fun _ ↦ idealView) Finset.univ
  refine ⟨_,NativeHints.read_gates k P g hg z,?_⟩
  simp_rw [pure_cost k g z] at hh
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem stored_at (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P J' : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L → I → Bits (dimension i)), (𝔼 l, price (X l) (dims (idx (t+1) i))) ≤ J'.eval i →
      ∀ (z : L → HelperEntropy.Observation i) (f : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (f l) (P.eval i)) →
        (𝔼 l, 𝔼 a, |score (translated i (X l a) (z l)) (f l) -
          score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (f l)|) ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := batches t dims hd hl (queryPoly P) J'
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with i hi
  intro L I _ _ _ _ X hx z f hf
  choose g hg h using fun l ↦ fix_label i P (X l) (f l) (hf l) (z l)
  exact (Finset.expect_le_expect (fun l _ ↦ h l)).trans (hi L I X hx g hg)

theorem affine (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P C : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L → I → Bits (dimension i)), (𝔼 l, price (X l) (dims (idx (t+1) i))) ≤ C.eval i →
      ∀ (A : L → PlantedMasks.Mask i) (v : L → Affine.Body i) (f : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (f l) (P.eval i)) →
        (𝔼 l, 𝔼 a, |IntervalDepth.observe i (IntervalCover.noise i) (f l) (X l a)
            (binaryEmbed (X l a) ᵥ* A l + v l) -
          IntervalDepth.observe i (IntervalCover.noise i) (f l) (X l a) 0|) ≤ ε i := by
  obtain ⟨ε,he,ht⟩ := stored_at t dims hd hl P C
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [ht] with i hi
  intro L I _ _ _ _ X hx A v f hf
  have h := hi L I X hx
  refine le_trans ?_ (add_le_add (h (fun l ↦ (-A l,v l)) f hf) (h (fun _ ↦ (0,0)) f hf))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [← query,IntervalDepth.translate]
  have hz := IntervalDepth.translate i (IntervalCover.noise i) (f l) (X l x) 0 0
  rw [neg_zero,vecMul_zero,add_zero,query] at hz
  rw [hz]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalLift
