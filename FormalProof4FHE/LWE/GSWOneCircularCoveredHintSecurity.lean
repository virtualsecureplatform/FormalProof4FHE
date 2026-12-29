import FormalProof4FHE.LWE.GSWOneCircularCoveredHintPairs

/-! # Reducing circular security to one internal block of changes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

open AnchoredHint (attachOne deltaAtKey layout nativeRange free lifted)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

/-! ## Comparing the endpoints with a common ordinary input -/

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "b" => width (atRoot k) - 2 * scale k
local notation "Ks" => Bits (free nativeRange k)
local notation "x" s:arg => lifted nativeRange k s
local notation "fixed" s:arg tag:arg t:arg =>
  AlternatingHint.fixed (layout nativeRange) k (lifted nativeRange k s) tag t
local notation "V" => TableSeed.Masks (layout nativeRange) k

local notation "m" => layout nativeRange
local notation "fee" => 𝔼 A, TableSeed.charge (layout nativeRange) k A
local notation "other" => 𝔼 Y, TableSeed.total (layout nativeRange) k Y
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "real" D:arg => BareTriangle.realMean k D
local notation "base" D:arg => score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) D
local notation "read" D:arg => SplitSeed.judge (layout nativeRange) k D
local notation "fit" => DimFamily.len (layout nativeRange) k * narrowPrecision (atRoot k) ≤ 2^(atRoot k)

theorem full_score (hk : idx ≤ k) (hn : fit) (D : ViewObserver k) (s : Ks) :
    |score (fixed s true true) (read D) - real D| ≤ (fee) + rho := by
  unfold score
  rw [← probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (AlternatingHint.sample m k (x s) true true).symm (read D))]
  simp only [ite_true,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← Finset.expect_const (ι := AlternatingHint.Pool m k)
    Finset.univ_nonempty (real D)]
  refine NativeBias.uniform_average _ _ fun r ↦ ?_
  rw [← expectation_congr_evalDist (Associated.law m k (x s) false),expectation_map,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact AlternatingHint.tagged_real m k (AlternatingHint.direction m k r)
    r.1 (x s) (AlternatingHint.noiseAt m k r) hk D
      (AlternatingHint.residual m k _ _ (fun _ _ ↦ Associated.bounded _ _) hn)

theorem uniform_score (hk : idx ≤ k) (D : ViewObserver k) (s : Ks) (Z : V) :
    |score (fixed s false false) (onRight Z (read D)) - base D| ≤ (other) := by
  rw [AnchoredHint.common,← Finset.expect_const (ι := AlternatingHint.Source m k)
    Finset.univ_nonempty (base D)]
  refine NativeBias.uniform_average _ _ fun T ↦ ?_
  let R := Fin (Nat.choose (DimFamily.len m k) 2) → Fin (DimFamily.len m k) → Associated.Tape idx
  rw [← Finset.expect_const (ι := R) Finset.univ_nonempty (base D)]
  refine NativeBias.uniform_average _ _ fun e ↦ ?_
  simp only [Bool.false_eq_true,ite_false,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  let H := AlternatingHint.hint b (fun _ ↦ false) T (x s) (AlternatingHint.fill m k e) false
  exact AlternatingHint.uniform m k hk D (H.1 + rows Z,H.2)

end

/-! ## An absolute comparison with only the internal changes outstanding -/

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "Ks" => Bits (free nativeRange k)
local notation "Test" => NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "fixed" s:arg tag:arg t:arg =>
  AlternatingHint.fixed (layout nativeRange) k (lifted nativeRange k s) tag t
local notation "cell" => Finset (Fin (free nativeRange k))
local notation "cells" => Bits (free nativeRange k) → Finset (Fin (free nativeRange k))

local notation "m" => layout nativeRange
local notation "fee" => 𝔼 A, TableSeed.charge (layout nativeRange) k A
local notation "other" => 𝔼 Y, TableSeed.total (layout nativeRange) k Y
local notation "eta" => NativeTriangle.cost (layout nativeRange) k
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "read" D:arg => SplitSeed.judge (layout nativeRange) k D
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "fit" => DimFamily.len (layout nativeRange) k * narrowPrecision (atRoot k) ≤ 2^(atRoot k)

/-- Both terms keep the ordinary samples and the very same exterior changes. -/
noncomputable def remaining (U : cell) (s : Ks) (F : Test) :=
  score (fixed s false true) (onRight (selected k ∅ s) F) -
    score (fixed s false true) (onRight (selected k U s) F)

noncomputable def risk (U : cells) (F : Test) :=
  𝔼 s, |remaining k (U s) s F|

theorem per_key (hk : idx ≤ k) (hn : fit) (D : ViewObserver k) (U : cell) (s : Ks) :
    |remaining k U s (read D) - MaskLift.target k D| ≤
      (eta + rho) + |change k s (selected k U s) (read D)| := by
  rw [remaining,← complete,MaskLift.target,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (full_score k hk hn D s)
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl
      (uniform_score k hk D s (selected k U s))))).trans ?_)
  rw [change,add_comm (|_ - _|) (other),← add_assoc,add_right_comm (fee) rho]
  exact add_le_add (add_le_add (TableSeed.costs m k hk) le_rfl) le_rfl

theorem difference (hk : idx ≤ k) (hn : fit) (D : ViewObserver k) (U : cells) :
    |adv D - risk k U (read D)| ≤ TableSeed.error k D +
      ((eta + rho) + (𝔼 s, |change k s (selected k (U s) s) (read D)|)) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (MaskLift.endpoints k D) ?_)
  rw [abs_sub_comm,risk,← Finset.expect_const (ι := Ks)
    Finset.univ_nonempty |MaskLift.target k D|,← Finset.expect_sub_distrib,
    ← Finset.expect_const (ι := Ks) Finset.univ_nonempty (eta + rho),← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  exact (abs_abs_sub_abs_le _ _).trans (per_key k hk hn D (U s) s)

end

/-! ## Security outside a hidden set and the remaining comparison -/

section

local notation "m" => layout nativeRange
local notation "cells" i:arg => Bits (free nativeRange i) → Finset (Fin (free nativeRange i))
local notation "Keys" i:arg => Bits (free nativeRange i)
local notation "Test" i:arg => NativeTriangle.Table (layout nativeRange) i ×
  NativeTriangle.Table (layout nativeRange) i → ProbComp Bool
local notation "Wire" i:arg => SplitSeed.signals (layout nativeRange) i
local notation "adv" i:arg D:arg =>
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "read" i:arg D:arg => SplitSeed.judge (layout nativeRange) i D
local notation "h" i:arg => twoWidths (atRoot i)

variable (U : ∀ i, cells i)

def Large : Prop :=
  ∀ᶠ i in atTop, Consistent (U i) ∧ ∀ s, h i ≤ (U i s).card

theorem exterior_security (hl : Hard twoWidths) (hu : Large U) (P J : Polynomial ℕ)
    (F : ∀ i, (Keys i) → (Test i))
    (hf : ∀ᶠ i in atTop, Few (U i) (F i) (J.eval i))
    (hd : ∀ᶠ i in atTop, ∀ s, Mixture (Wire i) (F i s) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (𝔼 s, |change i s (selected i (U i s) s) (F i s)|)) := by
  obtain ⟨ε,he,hs⟩ := security hl (budget P) J
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [smaller,hs,hu,hf,hd] with i hi hr hx hy hz
  exact ENNReal.ofReal_le_ofReal (partial_bound i (P := P) hi hr (U i) hx.1 hx.2 _ hy hz)

theorem close (hl : Hard twoWidths) (hu : Large U)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - risk i (U i) (read i (D i))|) := by
  have hv := exterior_security U hl hu (NativeTriangle.budget (SparseFlip.budget P)) 1
    (fun i _ ↦ read i (D i))
    (Eventually.of_forall fun i ↦ by
      rw [Polynomial.eval_one]
      exact stable (U i) (fun _ _ _ ↦ rfl))
    (smaller.mono fun i hi _ ↦ SplitSeed.efficient m i hi P (D i) (hd i))
  have hd' := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension twoWidths_fits hl
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (NativeFlip.zero_to_ideal hd' P D hd)
    (negligible_ofReal_add (negligible_ofReal_add (NativeTriangle.cost_small m)
      SparseFlip.small_loss) hv))
  filter_upwards [smaller,AlternatingHint.room m] with i hi hn
  exact ENNReal.ofReal_le_ofReal (difference i hi hn (D i) (U i))

theorem circular_iff (hl : Hard twoWidths) (hu : Large U) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (risk i (U i) (read i (D i)))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close U hl hu P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close U hl hu P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

def block (i : ℕ) : cells i :=
  fun _ ↦ Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (h i) (free nativeRange i)))

theorem size :
    ∀ᶠ i in atTop, ∀ s, (block i s).card = h i := by
  filter_upwards [AnchoredHint.shorter] with i hi
  intro s
  rw [block,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  exact min_eq_left ((twoWidths_fits _).trans
    (le_of_eq (AnchoredHint.match_size nativeRange i hi).symm))

theorem number :
    ∀ᶠ i in atTop, ∀ s,
      (Finset.univ.filter (fun c ↦ internal (block i s) c = true)).card = (h i).choose 2 := by
  filter_upwards [size] with i hi
  exact fun s ↦ by rw [count,hi]

theorem block_iff (hl : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (risk i (block i) (read i (D i)))) :=
  circular_iff block hl (size.mono fun _ hi ↦ ⟨fun _ _ _ ↦ rfl,fun s ↦ (hi s).ge⟩)

end

end FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
