import FormalProof4FHE.LWE.GSWOneCircularSingleOrbitSecurity

/-! # Averaging over complete mask rows in the stored key -/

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

/-! ## Ignoring all selected mask rows in a stored observer -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)
local notation "gate" => StoredParity.Circuit.wires k

local notation "Obs" => HelperEntropy.Observation k

local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

variable (U : Finset (Fin (dimension k)))

def addRows (A : Mask) : Obs :=
  (Matrix.of (fun i j ↦ if i ∈ U then A i j else 0),0)

def scrub (D : offer) : offer := fun X ↦ do
  let A ← $ᵗ Mask
  shifted k D (addRows k U A) X

def Blind (D : offer) :=
  ∀ A B : Mask, (∀ i ∉ U, A i = B i) → ∀ b : Y,
    accept (D (save (A,b))) = accept (D (save (B,b)))

theorem gates (P : Polynomial ℕ) {D : offer} (hd : Mixture gate D (P.eval k)) :
    Mixture gate (scrub k U D) ((queryPoly P).eval k) :=
  JointCompression.mixture ($ᵗ Mask) (D := fun A ↦ shifted k D (addRows k U A))
    (fun _ ↦ NativeShift.shifted_gates k P _ hd _)

theorem average (V : ProbComp (Store)) (D : offer) :
    score V (scrub k U D) = 𝔼 A, score V (shifted k D (addRows k U A)) := by
  unfold score scrub
  rw [← StoredParity.average]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  rw [evalDist_bind_bind_swap]

theorem blind (D : offer) : Blind k U (scrub k U D) := by
  intro A B h b
  have he (X : Mask) :
      (A,b) + addRows k U X = (B,b) + addRows k U (X + (A-B)) := by
    apply Prod.ext
    · ext i j
      by_cases hi : i ∈ U
      · simp [addRows,hi]
        abel
      simp [addRows,hi,h i hi]
    rfl
  simp only [scrub,NativeShift.shifted,unpack,readView_storeTranscript,Sketch.accept,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight (A-B)) _ _ fun X ↦ by
    simp only [Equiv.coe_addRight,he]

theorem uniform (D : offer) :
    score uniformView (scrub k U D) = score uniformView D := by
  rw [average]
  simp only [NativeShift.shift_ideal,Finset.expect_const Finset.univ_nonempty]

end

/-! ## The two conditional laws after averaging mask rows -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Law" => NativeMeasure.law k
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

variable (U : Finset (Fin (dimension k)))

def Off (s : Ks) := ∀ i ∈ U, s i = false

theorem shifted_score (Z : Label) (s : Ks) (D : offer) :
    Law Z s (scrub k U D) =
      𝔼 A, run (fresh k) s (addRows k U A + Z s) (rawTest D) := by
  rw [← law_eq,average]
  simp only [law_eq,NativeMeasure.shifted_law]

theorem vanish (A : Mask) (s : Ks) (hs : Off k U s) :
    NativeParity.offset s (addRows k U A) = 0 := by
  unfold NativeParity.offset
  have he : binaryEmbed s ᵥ* (addRows k U A).1 = 0 := by
    funext j
    rw [Matrix.vecMul,dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ U
      · simp [binaryEmbed,hs i hi]
      simp [addRows,hi]
  rw [he,sub_zero]
  rfl

theorem off (Z : Label) (s : Ks) (D : offer) (hs : Off k U s) :
    Law Z s (scrub k U D) = Law Z s D := by
  rw [shifted_score,NativeMeasure.law]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro A _
  rw [NativeParity.offset_run,NativeMeasure.offset_add,vanish k U A s hs,zero_add,
    ← NativeParity.offset_run]

theorem insert (A : Mask) (v : Y) {i : Fin N} (hi : i ∈ U) :
    addRows k U (A + rowMask i v) = NativePublic.offset i false v + addRows k U A := by
  apply Prod.ext
  · ext j c
    by_cases hj : j = i
    · subst j
      simp [addRows,NativePublic.offset,hi,add_comm]
    simp [addRows,NativePublic.offset,rowMask,hj]
  exact (zero_add _).symm

theorem on_bit (Z : Label) (s : Ks) (D : offer) {i : Fin N} (hi : i ∈ U) (hs : s i = true) :
    Law Z s (scrub k U D) = score uniformView D := by
  let f := fun A ↦ run (fresh k) s (addRows k U A + Z s) (rawTest D)
  have he (v : Y) : (𝔼 A, f A) = 𝔼 A, f (A + rowMask i v) :=
    (Fintype.expect_equiv (Equiv.addRight (rowMask i v)) _ _ fun _ ↦ rfl).symm
  rw [shifted_score,NativePublic.ideal_eq]
  change (𝔼 A, f A) = _
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Y))) Finset.univ_nonempty (𝔼 A, f A)]
  refine (Finset.expect_congr rfl (fun v _ ↦ he v)).trans ?_
  rw [Finset.expect_comm]
  simp only [f,insert k U _ _ hi,add_assoc]
  have hm (A : Mask) := NativePublic.miss (fresh k) s i (addRows k U A + Z s) (rawTest D)
  simp only [hs,Bool.not_true] at hm
  simp only [hm,Finset.expect_const Finset.univ_nonempty]

theorem law (Z : Label) (s : Ks) (D : offer) :
    Law Z s (scrub k U D) = if Off k U s then Law Z s D else score uniformView D := by
  split
  · exact off k U Z s D ‹_›
  rename_i h
  unfold Off at h
  push Not at h
  obtain ⟨i,hi,hs⟩ := h
  exact on_bit k U Z s D hi (by simpa using hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.ErasedRows
