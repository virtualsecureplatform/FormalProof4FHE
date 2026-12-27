import FormalProof4FHE.LWE.GSWOneCircularUniformCoverBounds

/-! # Records with unused bits on the uniform input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformCover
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

open ErasedRows (Off adv)
open IntervalBits (Covered Active digit)
open NativeHints (penalty)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Mask" => PlantedMasks.Mask k
local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Col" => Fin (count k)
local notation "Bit" => Fin (width k)
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept

variable {J : Type} [Fintype J]
local notation "Slot" => Option (Fin (dimension k))
local notation "inc" => IntervalBits.bump k

/-- At any required bit, a change at the indicated position preserves
the record and acceptance if either endpoint has the given record. -/
def Safe (F : Raw) (f : (Obs) → J) (s : Ks) (j : J) :=
  ∀ (c : Col) (b : Bit), cutoff k ≤ b.val → ∃ r : Slot, Active k s r ∧
    ∀ X, digit k X r c b.val = false →
      let X' := X + inc r c b.val
      f X = j ∨ f X' = j → f X' = f X ∧ ac F X' = ac F X

noncomputable def bound (F : Raw) (f : (Obs) → J) (s : Ks) (a : Bool) : Raw := fun X ↦
  if Safe k F f s (f X) then F X else pure a

noncomputable def missRate (F : Raw) (f : (Obs) → J) (s : Ks) (X : Obs) : ℝ :=
  if Safe k F f s (f X) then 0 else 1

omit [Fintype J] in
theorem bounded (F : Raw) (f : (Obs) → J) (s : Ks) (a : Bool) (j : J) :
    Flat k s (fun X ↦ if f X = j ∧ Safe k F f s j then ac F X - (if a then 1 else 0) else 0) := by
  apply flat
  intro c b hb hw
  by_cases hj : Safe k F f s j
  · obtain ⟨r,hr,he⟩ := hj c ⟨b,hw⟩ hb
    refine ⟨r,hr,?_⟩
    intro X hx
    by_cases hm : f X = j ∨ f (X + inc r c b) = j
    · obtain ⟨hf,ha⟩ := he X hx hm
      simp only [hf,ha]
    simp [(not_or.mp hm).1,(not_or.mp hm).2]
  exact ⟨none,trivial,fun _ _ ↦ by simp [hj]⟩

theorem flat_bound (F : Raw) (f : (Obs) → J) (s : Ks) (a : Bool) :
    Flat k s (ac (bound k F f s a)) := by
  let v : ℝ := if a then 1 else 0
  let g (j : J) (X : Obs) := if f X = j ∧ Safe k F f s j then ac F X - v else 0
  have he : ac (bound k F f s a) = fun X ↦ (∑ j, g j X) + v := by
    funext X
    rw [Finset.sum_eq_single (f X)]
    · by_cases h : Safe k F f s (f X)
      · simp [bound,h,g,NativeParity.accept]
      cases a <;> simp [bound,h,g,NativeParity.accept,v]
    · intro j _ hj
      simp [g,Ne.symm hj]
    simp
  rw [he]
  have hh := sum k s g (bounded k F f s a)
  intro u w
  simp only [IntervalBits.mass,Finset.expect_add_distrib]
  exact congrArg (· + 𝔼 _ : Mask, v) (hh u w)

theorem sandwich (F : Raw) (f : (Obs) → J) (s : Ks) :
    Bounds k s F (𝔼 X, missRate k F f s X) := by
  refine ⟨_,_,flat_bound k F f s false,flat_bound k F f s true,?_,?_⟩
  · intro X
    by_cases h : Safe k F f s (f X)
    · simp [bound,h,NativeParity.accept]
    have ha : ac F X ∈ Set.Icc (0:ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
        probOutput_le_one).trans_eq ENNReal.toReal_one⟩
    simpa [bound,h,NativeParity.accept] using ha
  apply le_of_eq
  apply Finset.expect_congr rfl
  intro X _
  by_cases h : Safe k F f s (f X) <;> simp [bound,missRate,h,NativeParity.accept]

/-- Records may even be chosen separately for each secret in the proof. -/
theorem recorded (D : offer) (f : (Ks) → (Obs) → J) :
    adv k D ≤ (𝔼 X, 𝔼 s, missRate k (rawTest D) (f s) s X) + (penalty k + penalty k) := by
  rw [Finset.expect_comm]
  exact finite k D _ (fun s ↦ sandwich k (rawTest D) (f s) s)

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformCover
