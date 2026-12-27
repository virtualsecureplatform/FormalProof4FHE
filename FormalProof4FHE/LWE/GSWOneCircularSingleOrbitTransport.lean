import FormalProof4FHE.LWE.GSWOneCircularShortOrbitSecurity
import FormalProof4FHE.LWE.GSWOneCircularSparseFlipCost

/-! # Averaging a single nonzero mask change over the secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SingleOrbit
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

/-! ## The public response offset commutes with randomization of the secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Law" => NativeMeasure.law k
local notation "tweak" => NativeHalf.flip k (NativePublic.first k)

local notation "a₀" => publicColumn (native k) (n := dimension k)
  (p := publicSamples k) (NativePublic.first k)
local notation "hi" => ((modulus k / 2 : ℕ) : ZMod (modulus k))
local notation "Obs" => HelperEntropy.Observation k

local notation "φ" => GSWMixedStoredView.shape (native k) (dimension k) (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)

theorem public_change (t : Ks) (X : Obs) :
    transformTranscript φ ω t (X + bump a₀ hi) =
      transformTranscript φ ω t X + bump a₀ hi := by
  apply Prod.ext
  · simp only [transformTranscript,bump,Prod.fst_add,add_zero]
  funext j
  simp only [transformTranscript,bump,Prod.fst_add,Prod.snd_add,add_zero,Pi.add_apply,mul_add]
  by_cases he : j = a₀
  · subst j
    simp only [GSWMixedStoredView.shape,GSWMixedRandomization.jointShape,publicColumn,
      Fin.addCases_left,GSWBinaryRandomization.rowSign,one_mul]
    abel
  simp [he]

theorem commute (D : offer) : tweak (randomize k D) = randomize k (tweak D) := by
  funext X
  simp only [NativeHalf.flip,NativeShift.shifted,randomize,SparseFlip.rotate,SparseFlip.applyRaw,
    unpack,readView_storeTranscript,public_change]

theorem fixed (D : offer) (s : Ks) :
    Law (self k) s D = observe k D s s := by
  rw [NativeHints.as_message,← law_eq]
  rfl

theorem stable (D : offer) (s : Ks) :
    |Law (self k) s (randomize k D) - 𝔼 t, Law (self k) t D| ≤ loss k := by
  simp_rw [fixed]
  exact SparseFlip.real_bound k D s

theorem center (D : offer) (s : Ks) :
    |delta k (randomize k D) s - 𝔼 t, delta k D t| ≤ loss k + loss k := by
  unfold delta
  rw [commute,Finset.expect_sub_distrib,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (stable k D s) (stable k (tweak D) s))

end

/-! ## A single nonzero shift and the whole public response gap -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "topGap" => NativeHalf.gap k (NativePublic.first k)

local notation "emptyMask" => (fun _ : Fin (dimension k) ↦ false)

theorem offset (x : Ks) (hx : emptyMask ≠ x) :
    (𝔼 s, (sign s emptyMask + sign s x)) = 1 := by
  have h := SelectedOrbit.flat k emptyMask x
  simp only [ShortOrbit.sign_empty,one_mul,ite_eq_right hx] at h
  simp only [ShortOrbit.sign_empty,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    h,add_zero]

theorem covered (D : offer) (x : Ks) (hx : emptyMask ≠ x) :
    |change k (randomize k D) emptyMask x - 𝔼 s, delta k D s| ≤ loss k + loss k := by
  let C := 𝔼 s, delta k D s
  let w := fun s ↦ sign s emptyMask + sign s x
  have he : (𝔼 s, w s) = 1 := offset k x hx
  have avg (z : ℝ) : (𝔼 s, w s * z) = z := by rw [← Finset.expect_mul,he,one_mul]
  rw [ShortOrbit.linear]
  change |(𝔼 s, w s * delta k (randomize k D) s) - C| ≤ _
  rw [← avg C,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine le_trans ?_ (avg (loss k + loss k)).le
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hw : 0 ≤ w s := by
    dsimp [w]
    rw [ShortOrbit.sign_empty,NativeDiagonal.signs]
    split <;> norm_num
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (center k D s) hw

theorem finite (D : offer) (x : Ks) (hx : emptyMask ≠ x) :
    topGap D ≤ |change k (randomize k D) emptyMask x| + (loss k + loss k) := by
  rw [ShortOrbit.gap_eq]
  let a := change k (randomize k D) emptyMask x
  have h' := abs_sub_le (0:ℝ) a (𝔼 s, delta k D s)
  rw [zero_sub,abs_neg,zero_sub,abs_neg] at h'
  exact h'.trans (add_le_add le_rfl (covered k D x hx))

end

end FormalProof4FHE.LWE.GSWOneCircular.SingleOrbit
