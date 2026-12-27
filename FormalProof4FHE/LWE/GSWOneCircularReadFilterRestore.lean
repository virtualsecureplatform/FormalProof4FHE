import FormalProof4FHE.LWE.GSWOneCircularReadFilterCount

/-! # Removing the adaptive record filter by successive comparisons -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ReadFilter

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

/-! ## Halving the remaining acceptance probability -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)
local notation "red" => NativeRecord.limit k

def Thin (r d : ℕ) (G : SetView) (D : offer) :=
  ∀ x, accept (D x) ≠ 0 → Sparse r d (G x)

variable (d : ℕ) (G : StoredParity.Circuit.View k → Pairs (dimension k))

noncomputable def rest (U : set) (D : offer) : offer := fun x ↦
  if (active U ∩ G x).card ≤ d then pure false else D x

theorem add (P : ProbComp View) (D : offer) (U : set) :
    score P D = score P (red d G U D) + score P (rest k d G U D) := by
  unfold Extrapolate.score
  rw [PartialSearch.event,PartialSearch.event,PartialSearch.event,← expectation_add]
  apply congrArg (expectation P)
  funext x
  unfold NativeRecord.limit rest
  split <;> simp

theorem recorded {D : offer} (hg : Records k G D) (U : set) :
    Records k G (rest k d G U D) := by
  intro X Z ha
  obtain ⟨he,hh⟩ := hg X Z ha
  refine ⟨he,?_⟩
  unfold test rest
  rw [he]
  split
  · rfl
  exact hh

variable {r : ℕ} {D : ViewObserver k}

theorem thin (ht : Thin k r d G D) (U : set) : Thin k r d G (rest k d G U D) := by
  intro x hx
  unfold rest at hx
  split at hx
  · simp [Sketch.accept] at hx
  exact ht _ hx

theorem cut (hr : 2 ≤ r) (ht : Thin k r d G D) (x : View) :
    (𝔼 U ∈ supports N r, accept (rest k d G U D x)) ≤ (1/2:ℝ) * accept (D x) := by
  have he (U : set) : accept (rest k d G U D x) =
      (if (active U ∩ G x).card ≤ d then 0 else (1:ℝ)) * accept (D x) := by
    unfold rest
    split <;> simp [Sketch.accept]
  simp_rw [he]
  rw [← Finset.expect_mul]
  by_cases hz : accept (D x) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (probability hr _ (ht x hz)) ENNReal.toReal_nonneg

theorem halved (hr : 2 ≤ r) (ht : Thin k r d G D) (P : ProbComp View) :
    (𝔼 U ∈ supports N r, score P (rest k d G U D)) ≤ (1/2:ℝ) * score P D := by
  have he (B : offer) : score P B = expectation P (fun x ↦ accept (B x)) :=
    PartialSearch.event P B
  simp_rw [he]
  rw [← expectation_const_mul]
  unfold expectation
  rw [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (cut k d G hr ht x) ENNReal.toReal_nonneg

end

/-! ## Both branches retain the same record -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "fix" => observe k
local notation "View" => StoredParity.Circuit.View k

noncomputable def bill (D : offer) := 𝔼 s, (fix D s s + fix D s (blank k))

noncomputable def gap (D : offer) := 𝔼 s, |fix D s s - fix D s (blank k)|

variable (r d : ℕ) (G : StoredParity.Circuit.View k → Pairs (dimension k))

noncomputable def cost (D : offer) :=
  𝔼 s, 𝔼 U ∈ supports N r, |difference k d G D s U|

theorem bound (D : offer) (s t : Ks) : 0 ≤ fix D s t ∧ fix D s t ≤ 1 := by
  rw [as_message]
  unfold Extrapolate.score
  exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
    probOutput_le_one).trans_eq ENNReal.toReal_one⟩

theorem two (D : offer) : bill k D ≤ 2 := by
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  linarith only [(bound k D s s).2,(bound k D s (blank k)).2]

theorem initial (D : offer) : gap k D ≤ bill k D := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (bound k D s s).1,
    abs_of_nonneg (bound k D s (blank k)).1])

theorem reduced (hr : 2 ≤ r) {D : offer} (ht : Thin k r d G D) :
    (𝔼 U ∈ supports N r, bill k (rest k d G U D)) ≤ 1/2 * bill k D := by
  unfold bill
  rw [Finset.expect_comm,Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [Finset.expect_add_distrib,mul_add]
  simp only [as_message]
  exact add_le_add (halved k d G hr ht _) (halved k d G hr ht _)

theorem comparison (hn : r ≤ N) (D : offer) :
    gap k D ≤ cost k r d G D + 𝔼 U ∈ supports N r, gap k (rest k d G U D) := by
  have hs : (supports N r).Nonempty :=
    Finset.card_pos.mp (by rw [SparseClique.size]; exact Nat.choose_pos hn)
  unfold gap cost
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.le_expect hs fun U _ ↦ ?_
  have he : fix D s s - fix D s (blank k) = difference k d G D s U +
      (fix (rest k d G U D) s s - fix (rest k d G U D) s (blank k)) := by
    simp only [difference,as_message]
    rw [add k d G _ D U,add k d G _ D U]
    ring
  rw [he]
  exact abs_add_le _ _

end

/-! ## Removing the read restriction by successive filters -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "View" => StoredParity.Circuit.View k

variable (r d : ℕ) (G : StoredParity.Circuit.View k → Pairs (dimension k))

/-- Every short sequence of failed filters is followed by a bounded comparison. -/
def Pass (ε : ℝ) : ℕ → offer → Prop
  | 0, _ => True
  | t+1, D => cost k r d G D ≤ ε ∧ ∀ U, Pass ε t (rest k d G U D)

theorem repeat_bound (hr : 2 ≤ r) (hn : r ≤ N) {ε : ℝ} (t : ℕ) (D : offer)
    (ht : Thin k r d G D) (hp : Pass k r d G ε t D) :
    gap k D ≤ (t:ℝ)*ε + (1/2:ℝ)^t * bill k D := by
  induction t generalizing D with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero,one_mul,zero_add]
    exact initial k D
  | succ t ih =>
    rw [Pass] at hp
    have he : (𝔼 U ∈ supports N r, gap k (rest k d G U D)) ≤
        (t:ℝ)*ε + (1/2:ℝ)^t * ((1/2)*bill k D) := by
      have hs : (supports N r).Nonempty :=
        Finset.card_pos.mp (by rw [SparseClique.size]; exact Nat.choose_pos hn)
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (reduced k r d G hr ht) (by positivity : 0 ≤ (1/2:ℝ)^t)))
      rw [← Finset.expect_const hs ((t:ℝ)*ε),Finset.mul_expect,← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun U _ ↦ ih _ (thin k d G ht U) (hp.2 U)
    refine ((comparison k r d G hn D).trans (add_le_add hp.1 he)).trans_eq ?_
    rw [pow_succ,Nat.cast_succ]
    ring

theorem restore (hr : 2 ≤ r) (hn : r ≤ N) {ε : ℝ} (t : ℕ) (D : offer)
    (ht : Thin k r d G D) (hp : Pass k r d G ε t D) :
    gap k D ≤ (t:ℝ)*ε + (1/2:ℝ)^t * 2 :=
  (repeat_bound k r d G hr hn t D ht hp).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (two k D) (by positivity)))

theorem advantage_le (D : offer) : adv D ≤ gap k D := by
  rw [advantage_eq,gap]
  exact Finset.abs_expect_le _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.ReadFilter
