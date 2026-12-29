import FormalProof4FHE.LWE.GSWOneCircularAlternatingHintComparison

/-! # Ordinary LWE samples with noisy linear observations of the same key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AlternatingHint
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
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths twoWidths_fits)

open TableShift (phase)
open SplitSeed (judge)

/-! ## The ordinary challenge and its version with the coefficient changes -/

section

variable (m : DimFamily) {S R : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (R i)]
    (X : ∀ i, S i → Bits (m.len i))
    (O : ∀ i, R i → Orientation m i)
    (M : ∀ i, R i → Source m i)
    (e : ∀ i, R i → Masks m i)
local notation "single" i:arg x:arg r:arg t:arg F:arg =>
  gap m i (O i r) (M i r) (X i x) (e i r) t F
local notation "read" i:arg D:arg => judge m i D
local notation "adv" i:arg D:arg =>
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "eta" i:arg => NativeTriangle.cost m i
local notation "rho" i:arg => StoredParity.Circuit.Correction.Worst.loss i
local notation "test" i:arg => NativeTriangle.Table m i × NativeTriangle.Table m i → ProbComp Bool
local notation "delta" i:arg D:arg => MaskLift.target i D

noncomputable def bias (i : ℕ) (flag : Bool) (F : test i) :=
  |𝔼 r, 𝔼 x, single i x r flag F|

local notation "both" i:arg flag:arg F:arg => bias m X O M e i flag F

def Allowed : Prop := ∀ᶠ i in atTop, ∀ x r, Fits m i (X i x) (e i r)

omit [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (R i)] in
theorem small_entries (he : ∀ᶠ i in atTop, ∀ r c j,
    (LatticeCrypto.centeredRepr (e i r c j)).natAbs ≤ narrowPrecision (atRoot i)) :
    Allowed m X e := by
  filter_upwards [he,room m] with i hi hn
  exact fun x r ↦ residual m i _ _ (hi r) hn

omit [∀ i, Nonempty (S i)] in
theorem unshifted (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      (𝔼 r, 𝔼 x, |single i x r false (read i (D i))|)) := by
  obtain ⟨δ,he,hu⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl
    (SparseFlip.budget (TableShift.budget P))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (NativeTriangle.cost_small m)
    (SparseBlank.price_small he))
  filter_upwards [hu,smaller,hx] with i hi hk hr
  obtain ⟨_,j,L,⟨hc,hi',he'⟩,hx⟩ := hr
  apply ENNReal.ofReal_le_ofReal
  exact Finset.expect_le Finset.univ_nonempty fun r _ ↦
    plain_mean m i (X i) (fun _ ↦ O i r) (fun _ ↦ M i r) (e i r) hk P hi
      ⟨j,L,hx,hc,hi',he'⟩ (D i) (hd i)

omit [∀ i, Nonempty (S i)] in
theorem plain (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (both i false (read i (D i)))) := by
  refine negligible_of_le ?_ (unshifted m X O M e hl hx P D hd)
  intro i
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.abs_expect_le Finset.univ _).trans ?_
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _

theorem transfer (i : ℕ) (hk : atRoot i ≤ i) (he : ∀ x r, Fits m i (X i x) (e i r))
    (D : ViewObserver i) :
    |adv i D - both i true (read i D)| ≤ TableSeed.error i D + (eta i + rho i) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (MaskLift.endpoints i D) ?_)
  rw [abs_sub_comm,bias]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_const (ι := R i) Finset.univ_nonempty (delta i D)]
  refine NativeBias.uniform_average _ _ fun r ↦ ?_
  rw [← Finset.expect_const (ι := S i) Finset.univ_nonempty (delta i D)]
  exact NativeBias.uniform_average _ _ fun x ↦ tagged_gap m i _ _ _ _ hk D (he x r)

theorem close (hl : Hard dimension) (he : Allowed m X e)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - both i true (read i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (NativeFlip.zero_to_ideal hl P D hd)
    (negligible_ofReal_add (NativeTriangle.cost_small m) SparseFlip.small_loss))
  filter_upwards [smaller,he] with i hi hv
  exact ENNReal.ofReal_le_ofReal (transfer m X O M e i hi hv (D i))

theorem circular_iff (hl : Hard dimension) (he : Allowed m X e) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (both i true (read i (D i)))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close m X O M e hl he P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close m X O M e hl he P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

def Hidden :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, test i),
    (∀ᶠ i in atTop, Mixture (SplitSeed.signals m i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (both i true (F i)))

theorem sufficient (hl : Hard dimension) (he : Allowed m X e)
    (hf : Hidden m X O M e) : Circular := by
  apply (circular_iff m X O M e hl he).mpr
  intro P D hd
  exact hf (NativeTriangle.budget (SparseFlip.budget P)) (fun i ↦ read i (D i))
    (smaller.mono fun i hi ↦ SplitSeed.efficient m i hi P (D i) (hd i))

end

/-! ## Sampling the independent alternating matrices and all narrow errors -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)

local notation "b" => width (atRoot k) - 2 * scale k
local notation "data" o:arg T:arg s:arg e:arg tag:arg =>
  hint (width (atRoot k) - 2 * scale k) o T s e tag
local notation "test" => NativeTriangle.Table m k × NativeTriangle.Table m k → ProbComp Bool
local notation "pairs" => Nat.choose (m.len k) 2
local notation "Raw" => Fin (Nat.choose (m.len k) 2) → Fin (m.len k) → Associated.Tape (atRoot k)
local notation "Pair" => NativeTriangle.Table m k × NativeTriangle.Table m k
local notation "tray" => BareTriangle.view m k
local notation "noise" =>
  ProbComp.sampleIID (Nat.choose (m.len k) 2)
    (ProbComp.sampleIID (m.len k) (narrow (atRoot k)))

abbrev Pool := Source m k × Raw

def fill (t : Raw) : Masks m k := fun c ↦ Associated.fill idx _ (t c)

theorem iid :
    evalDist (fill m k <$> ($ᵗ Raw)) = evalDist noise := by
  have h := evalDist_map_eq_of_evalDist_eq
    (FiniteProduct.evalDist_sampleIID_uniform (alpha := Fin (m.len k) → Associated.Tape idx) pairs)
    (fill m k)
  rw [← h]
  unfold fill ProbComp.sampleIID
  rw [FiniteProduct.map_fin_mOfFn_const]
  exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ (fun _ ↦ Associated.iid idx _)

def noiseAt (r : Pool m k) : Masks m k := fill m k r.2

def direction (_ : Pool m k) : Orientation m k := fun _ ↦ false

def fixed (s : Keys) (tag actual : Bool) : ProbComp (Pair) := do
  let T ← $ᵗ Source m k
  let e ← noise
  let Y ← if actual then tray s false else $ᵗ Tr
  pure (Y,hint b (fun _ ↦ false) T s e tag)

theorem sample (s : Keys) (tag actual : Bool) :
    evalDist (fixed m k s tag actual) = evalDist (do
      let r ← $ᵗ Pool m k
      let Y ← if actual then tray s false else $ᵗ Tr
      pure (Y,data (direction m k r) r.1 s (noiseAt m k r) tag)) := by
  rw [evalDist_bind ($ᵗ Pool m k),← FiniteProduct.evalDist_independent_uniform_product,
    ← evalDist_bind]
  simp only [fixed,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  rw [evalDist_bind noise,← iid,← evalDist_bind]
  simp only [noiseAt,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  rfl

theorem exact_gap (s : Keys) (tag : Bool) (F : test) :
    score (fixed m k s tag true) F - score (fixed m k s tag false) F =
      𝔼 r : Pool m k, gap m k (direction m k r) r.1 s (noiseAt m k r) tag F := by
  unfold score
  rw [← probOutput_congr rfl
    (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (sample m k s tag true).symm F),
    ← probOutput_congr rfl
    (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (sample m k s tag false).symm F)]
  simp only [ite_true,Bool.false_eq_true,ite_false,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  rw [← expectation_congr_evalDist (Associated.law m k s false),expectation_map,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

end

/-! ## Uniform alternating matrices and independent narrow noise -/

section

variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Bits (m.len i))
local notation "read" i:arg D:arg => judge m i D
local notation "test" i:arg => NativeTriangle.Table m i × NativeTriangle.Table m i → ProbComp Bool

noncomputable def advantageAt (i : ℕ) (tag : Bool) (F : test i) :=
  |𝔼 x, (score (fixed m i (X i x) tag true) F - score (fixed m i (X i x) tag false) F)|

theorem express (i : ℕ) (tag : Bool) (F : test i) :
    advantageAt m X i tag F =
      bias m X (direction m) (fun _ ↦ Prod.fst) (noiseAt m) i tag F := by
  simp_rw [advantageAt,exact_gap]
  rw [Finset.expect_comm]
  rfl

theorem original_matrices (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (advantageAt m X i false (read i (D i)))) := by
  simp_rw [express]
  exact plain m X _ _ _ hl hx P D hd

variable [∀ i, Nonempty (S i)]

theorem shifted (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (advantageAt m X i true (read i (D i)))) := by
  simp_rw [express]
  exact circular_iff m X _ _ _ hl (small_entries m X _ (Eventually.of_forall fun _ _ _ _ ↦
    Associated.bounded _ _))

theorem linear (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, test i),
      (∀ᶠ i in atTop, Mixture (SplitSeed.signals m i) (F i) (P.eval i)) →
        negligible (fun i ↦ ENNReal.ofReal (advantageAt m X i true (F i)))) :
    Circular := by
  apply (shifted m X hl).mpr
  intro P D hd
  exact hs (NativeTriangle.budget (SparseFlip.budget P)) (fun i ↦ read i (D i))
    (smaller.mono fun i hi ↦ SplitSeed.efficient m i hi P (D i) (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.AlternatingHint
