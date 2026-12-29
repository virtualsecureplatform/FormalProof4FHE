import FormalProof4FHE.LWE.GSWOneCircularTransversalCover

/-! # Different choices of positions for components of one stored observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Transversal
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open PrecisionGates (Positions heavy Avoids reads)
open FreeSet (aux amount)
open IntervalFifteen (bias price restoration)
open IntervalCover (noise)
open OuterLWE (value Close)
open DigitSlice (Observers)

/-! ## Combining component tests with different sets of positions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)
local notation "gadget" => native k
local notation "pub" => publicSamples k

def Sum (F : offer) (b : ℕ) (C : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → view → Bool),
    (∑ i, |p i|) ≤ C ∧ (∀ i, Builds S {f i} b ∧ Many k (f i)) ∧
    ∀ x, Sketch.accept (F x) = ∑ i, p i * Sketch.accept (pure (f i x))

theorem term {b : ℕ} {f : view → Bool} (hf : Builds S {f} b) (h : Many k f) :
    Sum k (pureD f) b 1 :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,by simp,fun _ ↦ ⟨hf,h⟩,fun _ ↦ by simp⟩

theorem mixed (F : offer) {b : ℕ}
    (h : ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → view → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Builds S {f i} b ∧ Grouped k (f i)) ∧
      ∀ x, Sketch.accept (F x) = ∑ i, p i * Sketch.accept (pure (f i x)))
    (hk : FreeSet.Ready k) : Sum k F b 1 := by
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := h
  refine ⟨I,inst,p,f,?_,fun i ↦ ⟨(hf i).1,grouped k hk (hf i).2⟩,he⟩
  simpa only [fun i ↦ abs_of_nonneg (hp i)] using ht.le

theorem bound (hk : FreeSet.Ready k) (F : offer) {b : ℕ} {C : ℝ} (hs : Sum k F b C)
    {ε : ℝ} (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) d ε) :
    advantage gadget N pub µ F ≤ C * max (restoration k + price k ε + price k ε) 0 := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding gadget N pub).symm
  obtain ⟨I,inst,p,f,hp,hf,he⟩ := hs
  let H := fun i x ↦ (pure (f i x) : ProbComp Bool)
  let δ := max (restoration k + price k ε + price k ε) 0
  have hu (i : I) : |score realView (H i) - score zeroView (H i)| ≤ δ := by
    obtain ⟨hh,ha⟩ := pure_bias k hk (hf i).2 (hc (f i) (hf i).1)
    exact (IntervalFifteen.compare k (H i)).trans ((add_le_add hh ha).trans (le_max_left _ _))
  have hv (X : ProbComp (view)) : score X F = ∑ i, p i * score X (H i) :=
    Sketch.linear X F p H he
  change |score realView F - score zeroView F| ≤ C*δ
  rw [hv,hv,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (le_max_right _ _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)

end

/-! ## Arbitrary polynomial gate counts with many usable sets of positions -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-- The gate polynomial P may have any degree. Each component may use
a different family of supports. Only the total absolute weight is charged. -/
theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P C : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : ViewObserver i, Sum i F (P.eval i) (C.eval i : ℕ) →
        advantage (native i) (dimension i) (publicSamples i) (noise i) F ≤ ε i := by
  obtain ⟨δ,hd,h⟩ := OuterLWE.family hl P
  have hp := IntervalFifteen.price_small hd
  have hu := negligible_ofReal_add (negligible_ofReal_add IntervalFifteen.restoration_small hp) hp
  have hm : negligible (fun i ↦ ENNReal.ofReal (max
      (restoration i + price i (δ i) + price i (δ i)) 0)) := by simpa using hu
  refine ⟨_,scaled C hm,?_⟩
  filter_upwards [FreeSet.ready] with i hi
  exact fun F hf ↦ bound i hi F hf (h i)

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P C : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, Sum i (F i) (P.eval i) (C.eval i : ℕ)) : DigitSlice.Secure noise F := by
  obtain ⟨ε,he,h⟩ := uniform hl P C
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hf] with i hi ht
  exact ENNReal.ofReal_le_ofReal (hi _ ht)

theorem arbitrary (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (f : ∀ k, StoredParity.Circuit.View k → Bool)
    (hf : ∀ᶠ i in atTop, Builds (StoredParity.Circuit.wires i) {f i} (P.eval i) ∧ Grouped i (f i)) :
    DigitSlice.Secure noise (fun i x ↦ pure (f i x)) := by
  apply secure hl P 1
  filter_upwards [FreeSet.ready,hf] with i hi ht
  rw [Polynomial.eval_one,Nat.cast_one]
  exact term i ht.1 (grouped i hi ht.2)

end

end FormalProof4FHE.LWE.GSWOneCircular.Transversal
