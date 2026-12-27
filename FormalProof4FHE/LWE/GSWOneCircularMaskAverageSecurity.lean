import FormalProof4FHE.LWE.GSWOneCircularMaskAverageComparison

/-! # The original GSW game with adaptive mask reads and unrestricted responses -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MaskAverage

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

open ReadFilter (Thin rest Pass Sparse)
open NativeAdaptive (counter)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

open AdaptiveProjection (Model translated_bound)
open ReadGates (work Flags)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
  (BatchSize input negate scaleCost bundle Has)

open MaskExchange (Tracks slice)
open ReadFilter (bill gap)

/-! ## Choosing the number of row tests and proving decay -/

section

theorem select (k : ℕ) (x : ℝ) (hx : (1/2:ℝ)^k ≤ x) (hu : x ≤ 1) :
    ∃ t ≤ k, x ≤ (1/256:ℝ)^t ∧ (1/256:ℝ)^t ≤ 256*x := by
  let p (t : ℕ) := x ≤ (1/256:ℝ)^t
  let t := Nat.findGreatest p k
  have ht : t ≤ k := Nat.findGreatest_le _
  have hp : p 0 := by simpa only [p,pow_zero] using hu
  refine ⟨t,ht,Nat.findGreatest_spec (Nat.zero_le k) hp,?_⟩
  rcases ht.eq_or_lt with he|hl
  · rw [he]
    have hn : 0 ≤ x := le_trans (by positivity) hx
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/256:ℝ) ≤ 1/2) k).trans
      (hx.trans (by linarith))
  have hh : ¬ p (t+1) := fun h ↦ Nat.not_succ_le_self t (Nat.le_findGreatest hl h)
  simp only [p,pow_succ] at hh
  linarith

theorem power (k : ℕ) {x g : ℝ} (hx : (1/2:ℝ)^k ≤ x) (hg : 0 ≤ g) (hu : g ≤ 2)
    (h : ∀ t ≤ k, g ≤ 16^t*x + (1/2:ℝ)^t*2) : g^8 ≤ 1679616*x := by
  by_cases hh : x ≤ 1
  · obtain ⟨t,ht,hy,hz⟩ := select k x hx hh
    have hk : (16:ℝ)^t*x ≤ (1/2:ℝ)^t := by
      refine (mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 16^t)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have he : g ≤ 3*(1/2:ℝ)^t := by linarith only [h t ht,hk]
    refine (pow_le_pow_left₀ hg he 8).trans ?_
    rw [mul_pow,pow_right_comm (1/2:ℝ) t 8]
    norm_num
    linarith only [hz]
  exact (pow_le_pow_left₀ hg hu 8).trans (by linarith only [hh])

theorem decay {g : ℕ → ℝ} (h : ∀ k, 0 ≤ g k)
    (hp : negligible (fun k ↦ ENNReal.ofReal ((g k)^8))) :
    negligible (fun k ↦ ENNReal.ofReal (g k)) := by
  apply SearchFiber.decay_of_square _ h
  apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
  apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
  simp only [← pow_mul]
  exact hp

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem negligible_toll {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (1679616 * toll i (max (ε i) 0))) := by
  have hs : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by
    simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le)] using he
  have hx := scaled 1679616 (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    (scaled 8 hs))
  simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat,toll] using hx

end

/-! ## Fresh GSW security with a short list of adaptively read mask rows -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "Wire" => StoredParity.Circuit.wires k

local notation "Maps" => Fin (dimension k) → StoredParity.Circuit.View k → Pairs (dimension k)
variable {m : ℕ} [NeZero m] (e : Fin m ↪ Fin (dimension k))

def Access (b : ℕ) (D : offer) :=
  ∃ (m : ℕ) (e : Fin m ↪ Pos) (G : Maps), 4*k ≤ m ∧
    Tracks k G D ∧ (∀ i, Flags k (G (e i)) b) ∧ Few k e G D

theorem estimate (hk : 6 ≤ k) (P B : Polynomial ℕ)
    {ε : ℝ} (hu : MaskExchange.Uniform k
      ((MaskExchange.cost + ReadGates.budget P B).eval k) ((MaskExchange.cost + B).eval k) ε)
    {D : offer} (hd : Mixture Wire D (P.eval k)) (hs : Access k (B.eval k) D) :
    (gap k D)^8 ≤ 1679616 * toll k (max ε 0) := by
  obtain ⟨q,E,G,hm,hr,hf,ht⟩ := hs
  have : NeZero q := ⟨by omega⟩
  have hp : 0 ≤ max ε 0 := le_max_right _ _
  have hz : 0 ≤ gap k D := Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  refine power k (le_add_of_nonneg_right (by positivity : 0 ≤ 8*max ε 0)) hz
    ((ReadFilter.initial k D).trans (ReadFilter.two k D)) ?_
  rw [Polynomial.eval_add,Polynomial.eval_add,MaskExchange.cost_eval] at hu
  have hg : MaskExchange.Uniform k (MaskExchange.price k + (ReadGates.budget P B).eval k)
      (MaskExchange.price k + B.eval k) (max ε 0) := by
    intro _ _ hd hf hr ht
    exact (hu _ _ hd hf hr ht).trans (le_max_left _ _)
  exact finite k E G (by omega) hm hp hg hf hr ht hd (ReadGates.bound k P B)

end

theorem uniform (h : Hard twoWidths) (P B : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Access i (B.eval i) D → (gap i D)^8 ≤ ε i := by
  obtain ⟨ε,he,hu⟩ := EndpointGates.uniform_bound h
    (MaskExchange.cost + ReadGates.budget P B) (MaskExchange.cost + B)
  refine ⟨_,negligible_toll he,?_⟩
  filter_upwards [hu,eventually_ge_atTop 6] with k hk hk'
  exact fun _ hd hs ↦ estimate k hk' P B hk hd hs

theorem security (h : Hard twoWidths) (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (hr : ∀ᶠ i in atTop, Access i (B.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform h P B
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (ReadFilter.advantage_le i (D i))) (decay ?_ ?_)
  · exact fun i ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hr] with i hi hi'
  exact ENNReal.ofReal_le_ofReal (hi (D i) (hd i) hi')

/-! ## A sufficient total count of mask entries across the chosen rows -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "View" => StoredParity.Circuit.View k

local notation "Graph" => Pairs (dimension k)

variable {m : ℕ} [NeZero m] (e : Fin m ↪ Fin (dimension k))
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))

variable (G : Fin (dimension k) → StoredParity.Circuit.View k → Pairs (dimension k))
local notation:max "late" i:arg => ReadFilter.rest k (capacity k) (G (e i)) all
local notation:max "early" i:arg => NativeRecord.limit k (capacity k) (G (e i)) all

omit [NeZero m] in
theorem of_total {D : offer} (h : ∀ v, accept (D v) ≠ 0 →
    2^62*(∑ i, (G (e i) v).card) ≤ m*(k+1)^9) : Few k e G D := by
  intro v hv
  have hh : (heavy k e G v).card * (k+1)^9 ≤ 2^58*(∑ i, (G (e i) v).card) := by
    rw [← smul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    refine (Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ (heavy k e G v)))
    intro i hi
    have ha := (Finset.mem_filter.mp hi).2
    rw [capacity,Nat.div_lt_iff_lt_mul (by positivity)] at ha
    rw [mul_comm]
    exact ha.le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k+1)^9 by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [← mul_assoc]
  exact h v hv

end

theorem total (h : Hard twoWidths) (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (hr : ∀ᶠ i in atTop,
      ∃ G, Tracks i G (D i) ∧ (∀ j, Flags i (G j) (B.eval i)) ∧
        ∀ v, accept (D i v) ≠ 0 → 2^61*(∑ j, (G j v).card) ≤ (i+1)^14) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply security h P B D hd
  filter_upwards [hr,eventually_ge_atTop 1] with i hi hk
  obtain ⟨G,hg,hf,ht⟩ := hi
  refine ⟨dimension i,Function.Embedding.refl _,G,?_,hg,hf,of_total i _ _ ?_⟩
  · rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hh : (i+1)^2 ≤ (i+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  intro v hv
  have hh := Nat.mul_le_mul_left 2 (ht v hv)
  rw [← mul_assoc,show 2*2^61=2^62 by decide] at hh
  refine hh.trans_eq ?_
  rw [show 14=5+9 by decide,pow_add,← mul_assoc]
  exact congrArg (· * (i+1)^9)
    (Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq i).symm

end FormalProof4FHE.LWE.GSWOneCircular.MaskAverage
