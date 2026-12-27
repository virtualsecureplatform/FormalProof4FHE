import FormalProof4FHE.LWE.GSWOneCircularMaskAverageRows

/-! # Averaging over signed exchanges in a fixed list of rows -/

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

/-! ## Averaging over possible occupied rows without revealing the secret -/

section

variable (k : ℕ)
local notation "fix" => observe k
local notation "View" => StoredParity.Circuit.View k

variable {m : ℕ} [NeZero m] (e : Fin m ↪ Fin (dimension k))
local notation "Key" => Fin m → Bool
local notation "Idx" => Fin m
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))

variable (G : Fin (dimension k) → StoredParity.Circuit.View k → Pairs (dimension k))
local notation:max "late" i:arg => ReadFilter.rest k (capacity k) (G (e i)) all
local notation:max "early" i:arg => NativeRecord.limit k (capacity k) (G (e i)) all

theorem weight {y : Key} (h : ¬ low y) (z : ℝ) (hz : 0 ≤ z) :
    z ≤ 8 * (𝔼 i, if y i = true then z else 0) := by
  have hm := NeZero.pos m
  have hm' : (m:ℝ) ≤ 8 * (ones y).card := by
    unfold low at h
    exact_mod_cast (show m ≤ 8*(ones y).card by omega)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity),← mul_assoc,mul_comm z]
  exact mul_le_mul_of_nonneg_right hm' hz

variable (D : ViewObserver k) (s : Bits (dimension k))

noncomputable def value := |fix D s s - fix D s (blank k)|

omit [NeZero m] in
theorem split (i : Idx) :
    value k D s ≤ value k (early i D) s + value k (late i D) s := by
  have he : fix D s s - fix D s (blank k) =
      (fix (early i D) s s - fix (early i D) s (blank k)) +
      (fix (late i D) s s - fix (late i D) s (blank k)) := by
    simp only [as_message]
    rw [ReadFilter.add k (capacity k) (G (e i)) _ D all,
      ReadFilter.add k (capacity k) (G (e i)) _ D all]
    ring
  unfold value
  rw [he]
  exact abs_add_le _ _

theorem limit : value k D s ≤ 1 := by
  obtain ⟨a,b⟩ := ReadFilter.bound k D s s
  obtain ⟨c,d⟩ := ReadFilter.bound k D s (blank k)
  exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩

theorem point :
    value k D s ≤ (if low (s ∘ e) then 1 else 0) +
      8 * (𝔼 i, ((if s (e i) = true then value k (early i D) s else 0) +
        value k (late i D) s)) := by
  by_cases h : low (s ∘ e)
  · rw [ite_eq_left h]
    refine (limit k D s).trans (le_add_of_nonneg_right ?_)
    unfold value
    positivity
  rw [ite_eq_right h,zero_add]
  refine (weight h (value k D s) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Finset.expect_le_expect fun i _ ↦ ?_
  simp only [Function.comp_apply]
  split
  · exact split k e G D s i
  rw [zero_add]
  exact abs_nonneg _

theorem comparison (hm : 24 ≤ m) (hk : 4*k ≤ m) :
    gap k D ≤ (1/2:ℝ)^k +
      8 * ((𝔼 i, slice k (e i) (early i D)) + (𝔼 i, gap k (late i D))) := by
  refine (Finset.expect_le_expect (fun s _ ↦ point k e G D s)).trans ?_
  rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_comm]
  refine add_le_add (rare k e hm hk) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  rw [Finset.expect_add_distrib]
  exact le_rfl

end

/-! ## Controlling a sequence of failed row tests -/

section

variable (k : ℕ)
local notation "View" => StoredParity.Circuit.View k

variable {m : ℕ} [NeZero m] (e : Fin m ↪ Fin (dimension k))
local notation "Idx" => Fin m
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))

variable (G : Fin (dimension k) → StoredParity.Circuit.View k → Pairs (dimension k))
local notation:max "late" i:arg => ReadFilter.rest k (capacity k) (G (e i)) all
local notation:max "early" i:arg => NativeRecord.limit k (capacity k) (G (e i)) all

noncomputable def toll (k : ℕ) (ε : ℝ) := (1/2:ℝ)^k + 8*ε

theorem add_step (t : ℕ) {ε : ℝ} (he : 0 ≤ ε) (x : ℝ) :
    (1/2:ℝ)^k + 8*(ε + (16^t*toll k ε + (1/2:ℝ)^t*(1/16*x))) ≤
      16^(t+1)*toll k ε + (1/2:ℝ)^(t+1)*x := by
  have hn : 0 ≤ toll k ε := by unfold toll; positivity
  have hp := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := t)) hn
  rw [pow_succ,pow_succ]
  unfold toll at *
  linarith only [hp,hn]

variable {a b g : ℕ} {ε : ℝ} {D : ViewObserver k}
    (hm : 24 ≤ m) (hk : 4*k ≤ m) (he : 0 ≤ ε)
    (hu : MaskExchange.Uniform k (MaskExchange.price k+g) (MaskExchange.price k+b) ε)
    (hf : ∀ i, Flags k (G (e i)) b)
    (hr : Tracks k G D) (ht : Few k e G D) (hd : Mixture (StoredParity.Circuit.wires k) D a)

include hm hk he hu hf hr ht hd

theorem steps (t : ℕ) (h : a + t*work k b ≤ g) :
    gap k D ≤ 16^t*toll k ε + (1/2:ℝ)^t*bill k D := by
  induction t generalizing a D with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact (ReadFilter.initial k D).trans
      (le_add_of_nonneg_left (by unfold toll; positivity))
  | succ t ih =>
    rw [Nat.succ_mul] at h
    refine (comparison k e G D hm hk).trans (le_trans ?_ (add_step k t he _))
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
      exact MaskExchange.one k hu (early_tracks k e G hr i) (e i)
        (ReadGates.increase k (ReadGates.limit k (capacity k) all (hf i) hd)
          (by omega)) (hf i) (early_few k e G D i)
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (reduced k e G ht) (by positivity : 0 ≤ (1/2:ℝ)^t)))
    rw [← Finset.expect_const Finset.univ_nonempty ((16:ℝ)^t*toll k ε) (ι := Idx),
      Finset.mul_expect,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    exact ih (late_tracks k e G hr i) (late_few k e G ht i)
      (ReadGates.remainder k (capacity k) all (hf i) hd) (by omega)

theorem finite (h : a+k*work k b ≤ g) (t : ℕ) (ht' : t ≤ k) :
    gap k D ≤ 16^t*toll k ε + (1/2:ℝ)^t*2 :=
  (steps k e G hm hk he hu hf hr ht hd t
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ht') _).trans h)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ReadFilter.two k D) (by positivity)))

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskAverage
