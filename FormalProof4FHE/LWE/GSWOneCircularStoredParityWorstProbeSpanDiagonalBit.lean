import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanCriterion

/-! # A single verification parity including the zero secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

open IntervalCover.Circuit.Gates.Decode (unpack)

def diagonalBit (v : V) (a : Secret k) :=
  Point.passes k (origin N, unpack (native k) (publicSamples k) v) a a &&
    decide (step k (Point.orient k) f v a = a)

def oddBit (v : V) := sweep (diagonalBit k f v)

theorem diagonal_value (x : Sample k) (hx : x ∈ support (source k))
    (hs : Point.Sound k x) :
    oddBit k f (save x.2) = decide (step k (Point.orient k) f (save x.2) x.1 = x.1) := by
  refine Eq.trans ?_ (sweep_single x.1 _)
  apply congrArg sweep
  funext a
  unfold diagonalBit
  rw [unpack,readView_storeTranscript]
  have he : Point.passes k (origin N,x.2) a a = Point.passes k x a a := rfl
  rw [he]
  by_cases h : a = x.1
  · simp [h,Point.diagonal k x hx]
  have hf : Point.passes k x a a = false := Bool.eq_false_iff.mpr fun hp ↦ h (hs a a hp)
  simp [hf,h]

noncomputable def live (d : V → Bool) :=
  expectation (source k) fun x ↦ if d (save x.2) then (1:ℝ) else 0

noncomputable def flat (d : V → Bool) :=
  𝔼 X : Batch k, if d (save X) then (1:ℝ) else 0

theorem live_close (hk : 2 ≤ k) (F : ∀ i, Guess i) :
    |live k (oddBit k (F k)) - wins k (F k)| ≤ (1/2:ℝ)^k := by
  apply le_trans _ (Point.sound k hk)
  rw [Correction.Affine.Digits.Feedback.fixed k (Point.orient k) F,live,← SquaredBias.expectation_sub]
  unfold expectation
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    unfold Point.bad Correction.Affine.Digits.Feedback.center
    by_cases hs : Point.Sound k x
    · rw [diagonal_value k _ x hx hs,ite_eq_left hs]
      simp
    rw [ite_eq_right hs]
    split_ifs <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
