import FormalProof4FHE.LWE.GSWOneCircularErasedRowsConditional

/-! # An unconditional bound for any number of omitted rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ErasedRows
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Law" => NativeMeasure.law k

local notation "Obs" => HelperEntropy.Observation k

local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

local notation "Mask" => PlantedMasks.Mask k
local notation "realView" => GSWOneCircular.real (native k) N (publicSamples k) (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N (publicSamples k) (fresh k)

variable (U : Finset (Fin (dimension k)))

theorem same (D : offer) (h : Blind k U D) (X : Obs) :
    accept (scrub k U D (save X)) = accept (D (save X)) := by
  have he (A : Mask) : accept (shifted k D (addRows k U A) (save X)) = accept (D (save X)) := by
    simp only [NativeShift.shifted,unpack,readView_storeTranscript]
    obtain ⟨B,b⟩ := X
    simp only [addRows,Prod.mk_add_mk,add_zero]
    refine h _ _ (fun i hi ↦ ?_) _
    funext j
    simp [hi]
  change score (pure (save X)) (scrub k U D) = _
  rw [average]
  simp only [as_expectation,expectation_pure,he,Finset.expect_const Finset.univ_nonempty]

theorem fixed (D : offer) (h : Blind k U D) (Z : Label) (s : Ks) :
    Law Z s (scrub k U D) = Law Z s D := by
  rw [← law_eq,← law_eq]
  simp only [as_expectation,NativeOrbit.actual,NativeHints.translated,expectation_map,same k U D h]

theorem close (D : offer) (h : Blind k U D) (s : Ks) (Z Z' : Label) :
    |Law Z s D - Law Z' s D| ≤ if Off k U s then (1:ℝ) else 0 := by
  split
  · have hb (B : Label) : Law B s D ∈ Set.Icc (0:ℝ) 1 := by
      rw [← law_eq]
      exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
        probOutput_le_one).trans_eq ENNReal.toReal_one⟩
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hb Z').1).trans (hb Z).2,
      (sub_le_self _ (hb Z).1).trans (hb Z').2⟩
  rename_i ho
  rw [← fixed k U D h Z,← fixed k U D h Z',law,law,ite_eq_right ho,ite_eq_right ho,
    sub_self,abs_zero]

theorem unconditional (D : offer) (h : Blind k U D) :
    adv k D ≤ (1/2:ℝ)^U.card := by
  change |score realView D - score zeroView D| ≤ _
  rw [← NativeMeasure.real_law,← NativeMeasure.zero_law,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (Finset.expect_le_expect fun s _ ↦ close k U D h s _ _).trans ?_
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm,condition k U (fun _ ↦ 1)]
  rw [Finset.expect_const Finset.univ_nonempty]

end

section

variable (U : ∀ i, Finset (Fin (dimension i)))

theorem logarithmic (c : ℕ)
    (hc : ∀ᶠ i in atTop, (U i).card ≤ c * Nat.log 2 (i+1)) : SmallSet U := by
  refine ⟨(Polynomial.X+1)^c,?_⟩
  filter_upwards [hc] with i hi
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans ?_
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) c

theorem many (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(U i).card)))
    (D : ∀ i, ViewObserver i) (hd : ∀ᶠ i in atTop, Blind i (U i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ hu
  filter_upwards [hd] with i hi
  exact ENNReal.ofReal_le_ofReal (unconditional i _ _ hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.ErasedRows
