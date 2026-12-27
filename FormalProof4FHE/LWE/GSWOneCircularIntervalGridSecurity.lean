import FormalProof4FHE.LWE.GSWOneCircularIntervalGridComparison

/-! # Unboundedly many top levels with the reusable interval sampler -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalGrid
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
open IntervalCover (noise)
open IntervalDepth (observe law)
open NativeHints (body upperPart lower_bound penalty decomposition)
open ParityGrid (Place free encode turn model model_shift turn_symm)
open NativeCarry (shift)

/-! ## Security of the affine approximation at arbitrary fixed precision -/

section

variable (a : ℕ)

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem error_small (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Place i a) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) → error i e f ≤ ε i := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2)
  obtain ⟨ε,hε,ht⟩ := IntervalLift.affine (depth (a+2)) dimension (fun _ ↦ le_rfl)
    hl P (Polynomial.C c)
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht,room (show a+2 ≠ 0 by omega),eventually_ge_atTop 2] with i hi hr hk
  intro e f hf
  have hx : (𝔼 l, price (encode e l) (dimension (idx (depth (a+2)+1) i))) ≤
      (Polynomial.C c).eval i := by
    rw [Polynomial.eval_C]
    exact Finset.expect_le Finset.univ_nonempty fun l _ ↦
      (ParityGrid.cost (ParityGrid.covered i (by omega)) (by omega) hr e l).trans hc
  obtain ⟨A,v,hz⟩ := ParityGrid.model_affine i e hk
  have hb := hi _ _ (encode e) hx A v (fun _ ↦ f) (fun _ ↦ hf)
  refine le_trans (le_of_eq ?_) hb
  refine Finset.expect_congr rfl fun l _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
  rw [hz l _ ⟨x,rfl⟩]

theorem comparison (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Place i a) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          |Adv i f - gap i e f| ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := error_small a hl P
  refine ⟨_,negligible_ofReal_add NativeHints.penalty_small hε,?_⟩
  filter_upwards [ht,IntervalCover.eventually_ready] with i hi hk
  exact fun e f hf ↦ (bound i e hk f).trans (add_le_add le_rfl (hi e f hf))

theorem iff_gap (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (e : ∀ i, Place i a) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (gap i (e i) (f i))) := by
  obtain ⟨ε,hε,ht⟩ := comparison a hl P
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h hε)
    filter_upwards [ht] with i hi
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (hi (e i) _ (hf i))).1]
  intro h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h hε)
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (hi (e i) _ (hf i))).2]

theorem uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f : ViewObserver i,
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          ParityGrid.Reads i a f → Adv i f ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := comparison a hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with i hi
  intro f hf hr
  have h := hi (ParityGrid.place i a) f hf
  rw [vanish _ _ _ hr,sub_zero] at h
  exact (le_abs_self _).trans h

end

/-! ## One unbounded precision schedule for all polynomial observers -/

section

open scoped Topology
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
open Mixed.Erase.Packing.Random.Grid.Sweep.Growing (schedule)

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

/-- The schedule is independent of the polynomial gate budget, observer,
and placement of the parity table. The sampler is fixed. -/
def UniformThrough (r : ℕ → ℕ) :=
  ∀ a : ℕ → ℕ, (∀ᶠ i in atTop, a i ≤ r i) → ∀ P : Polynomial ℕ,
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Place i (a i)) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          |Adv i f - gap i e f| ≤ ε i

theorem growing (hl : Hard dimension) :
    ∃ r : ℕ → ℕ, Monotone r ∧ Tendsto r atTop atTop ∧ UniformThrough r := by
  let _ : Countable (Polynomial ℕ) :=
    (show Countable (AddMonoidAlgebra ℕ ℕ) from AddMonoidAlgebra.coeff_injective.countable)
  choose ε he hs using fun c ↦ comparison c hl
  let Q := fun (x : Polynomial ℕ × ℕ) (c i : ℕ) ↦
    (∀ (e : Place i c) (f : ViewObserver i),
      Mixture (StoredParity.Circuit.wires i) f (x.1.eval i) →
        |Adv i f - gap i e f| ≤ ε c x.1 i) ∧
    (i:ℝ)^x.2 * max (ε c x.1 i) 0 ≤ 1 / ((i:ℝ)+1)
  have hQ (x c) : ∀ᶠ i in atTop, Q x c i :=
    (hs c x.1).and (IntervalDepth.uniform_rate (he c x.1) x.2)
  obtain ⟨r,hm,ht,h⟩ := schedule Q hQ
  refine ⟨r,hm,ht,?_⟩
  intro a ha P
  refine ⟨fun i ↦ max (ε (a i) P i) 0,?_,?_⟩
  · rw [negligible_ofReal_iff (fun i ↦ le_max_right _ _)]
    intro b
    have hu : Tendsto (fun i : ℕ ↦ 1 / ((i:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun i : ℕ ↦ show (i:ℝ) ≤ i + 1 by linarith) tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (by positivity)
      (le_max_right _ _)) ?_ hu
    filter_upwards [h (P,b),ha] with i hi hi'
    exact (hi _ hi').2
  filter_upwards [h (P,0),ha] with i hi hi'
  exact fun e f hf ↦ ((hi _ hi').1 e f hf).trans (le_max_left _ _)

theorem family {r : ℕ → ℕ} (h : UniformThrough r) (a : ℕ → ℕ)
    (ha : ∀ᶠ i in atTop, a i ≤ r i) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (hr : ∀ᶠ i in atTop, ParityGrid.Reads i (a i) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) := by
  obtain ⟨ε,hε,ht⟩ := h a ha P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ht,hr] with i hi hu
  have hh := hi (ParityGrid.place i (a i)) _ (hf i)
  rw [vanish _ _ _ hu,sub_zero] at hh
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hh)

/-- This equivalence concerns arbitrary polynomial observers of the
complete stored key. The right side still contains a signed comparison. -/
theorem complete_iff {r : ℕ → ℕ} (h : UniformThrough r) (a : ℕ → ℕ)
    (ha : ∀ᶠ i in atTop, a i ≤ r i) (e : ∀ i, Place i (a i)) :
    (∀ d, Operational.Through IntervalCover.noise d) ↔
    ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (e i) (f i))) := by
  constructor
  · intro hu P f hf
    obtain ⟨ε,hε,ht⟩ := h a ha P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (show negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) from
        hu P.natDegree P f le_rfl hf) hε)
    filter_upwards [ht] with i hi
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (hi (e i) _ (hf i))).1]
  intro hu d P f _ hf
  obtain ⟨ε,hε,ht⟩ := h a ha P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hu P f hf) hε)
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (hi (e i) _ (hf i))).2]

theorem fixed_levels (hl : Hard dimension) (a : ℕ)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hr : ∀ᶠ i in atTop, ParityGrid.Reads i a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) := by
  obtain ⟨ε,hε,ht⟩ := uniform a hl P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ht,hr] with i hi hu
  exact ENNReal.ofReal_le_ofReal (hi _ (hf i) hu)

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ r : ℕ → ℕ, Monotone r ∧ Tendsto r atTop atTop ∧ UniformThrough r ∧
      ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
        (∀ᶠ i in atTop, ParityGrid.Reads i (r i) (f i)) →
          negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) := by
  obtain ⟨hc,hg⟩ := Operational.interval_family hl
  obtain ⟨r,hm,ht,h⟩ := growing hl
  exact ⟨hc,hg,r,hm,ht,h,family h r (Eventually.of_forall fun _ ↦ le_rfl)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalGrid
