import FormalProof4FHE.LWE.GSWOneCircularUniformCoverSecurity
import FormalProof4FHE.LWE.GSWOneCircularSketchEnvelope

/-! # A common small shift before exposing a choice of full columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreeColumns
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
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

/-! ## Small shifts shared across all choices of fully visible columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Y" => Affine.Body k

local notation "Q" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "μ" => IntervalBits.mass k
local notation "Step" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)

local notation "SetC" => Finset (Fin (count k))
local notation "source" => GSWOneCircular.weight k

theorem digit_split (x : Q) :
    ∃ r : Q, (LatticeCrypto.centeredRepr r).natAbs ≤ source ∧ ∃ a : Q, x = Step * a + r := by
  have h : 0 < source := Nat.two_pow_pos _
  obtain ⟨a,r,he,hr⟩ := NativeMeasure.split_word source source (by positivity) (by simp) x
  rw [Int.cast_natCast,GSWOneCircular.weight,Nat.cast_pow,Nat.cast_ofNat] at he
  exact ⟨r,hr,a,he⟩

noncomputable def low (w : Y) : Y := fun j ↦ (digit_split k (w j)).choose

theorem small (w : Y) (j : Col) : (LatticeCrypto.centeredRepr (low k w j)).natAbs ≤ source :=
  (digit_split k (w j)).choose_spec.1

theorem at_col (I : SetC) (u v : Y) (j : Col) :
    mix I u v j = if j ∈ I then v j else u j := by
  by_cases hj : j ∈ I <;> simp [Sketch.Rectangle.mix,Sketch.fill,Sketch.restrict,hj]

theorem displacement (I : SetC) (w : Y) :
    ∃ d : Y, (∀ j ∈ I, d j = 0) ∧ mix I w (low k w) = low k w + Step • d := by
  choose z hz using fun j ↦ (digit_split k (w j)).choose_spec.2
  refine ⟨fun j ↦ if j ∈ I then 0 else z j,fun j hj ↦ ite_eq_left hj,?_⟩
  funext j
  by_cases hj : j ∈ I
  · simp [at_col,hj]
  simp only [at_col,hj,ite_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (hz j).trans (add_comm _ _)

/-- The perturbation is made once, before looking at any records. -/
noncomputable def changed (s : Ks) (v : Y) (F : Raw) :=
  𝔼 u : Y, run (fresh k) s (0,v + low k u) F

theorem close (s : Ks) (v : Y) (F : Raw) :
    |changed k s v F - run (fresh k) s (0,v) F| ≤ penalty k := by
  rw [changed]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const
    (s := (Finset.univ : Finset (Y))) Finset.univ_nonempty (run (fresh k) s (0,v) F)]
  refine uniform_average _ _ fun u ↦ ?_
  have ht := NativeMeasure.noise (wideRadius k) (retries k) source s (0,v) F (low k u) (small k u)
  rw [Prod.mk_add_mk,zero_add,add_comm (low k u)] at ht
  exact ht

theorem formula (s : Ks) (v : Y) (F : Raw) :
    run (fresh k) s (0,v) F = expectation Tape (fun e ↦ μ (ac F) s (v + e)) := by
  rw [UniformCover.formula]
  simp only [NativeParity.offset,vecMul_zero,sub_zero,add_comm _ v]

def exchange (I : SetC) (z : (Y) × (Y)) : (Y) × (Y) :=
  (mix I z.1 z.2,mix I z.2 z.1)

theorem inverse (I : SetC) : Function.Involutive (exchange k I) := by
  intro z
  exact Prod.ext (funext fun j ↦ by simp only [exchange,at_col]; split <;> rfl)
    (funext fun j ↦ by simp only [exchange,at_col]; split <;> rfl)

theorem independent (I : SetC) (g : (Y) → ℝ) :
    (𝔼 u : Y, g (mix I u (low k u))) = 𝔼 w : Y, 𝔼 u : Y, g (mix I w (low k u)) := by
  let e := Function.Involutive.toPerm _ (inverse k I)
  have he (z : (Y) × (Y)) :
      mix I z.1 (low k z.1) = mix I (e z).1 (low k (e z).2) := by
    change _ = mix I (mix I z.1 z.2) (low k (mix I z.2 z.1))
    funext j
    by_cases hj : j ∈ I <;> simp [at_col,low,hj]
  have ht := Fintype.expect_equiv e (fun z ↦ g (mix I z.1 (low k z.1)))
    (fun z ↦ g (mix I z.1 (low k z.2))) (fun z ↦ congrArg g (he z))
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at ht
  simpa only [Finset.expect_const Finset.univ_nonempty] using ht

end

/-! ## Keeping selected responses and making the others uniform -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Y" => Affine.Body k

local notation "VFun" => HelperEntropy.Observation k → ℝ
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "μ" => IntervalBits.mass k
local notation "Step" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)
local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)

local notation "SetC" => Finset (Fin (count k))

noncomputable def trial (I : SetC) (s : Ks) (v : Y) (F : Raw) :=
  expectation Tape (fun e ↦ Sketch.Rectangle.observe s (v + e) (rawResponse F) I)

noncomputable def retained (I : SetC) (s : Ks) (v : Y) (F : Raw) :=
  𝔼 u : Y, trial k I s (v + low k u) F

theorem draw (I : SetC) (s : Ks) (v y : Y) (F : Raw) :
    (𝔼 w : Y, μ (ac F) s (v + mix I w y)) =
      Sketch.Rectangle.observe s (v + y) (rawResponse F) I := by
  unfold IntervalBits.mass Sketch.Rectangle.observe
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  refine Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + v)) _ _ fun w ↦ ?_
  have he : binaryEmbed s ᵥ* A + (v + mix I w y) =
      mix I (binaryEmbed s ᵥ* A + v + w) (binaryEmbed s ᵥ* A + (v + y)) := by
    funext j
    simp only [Pi.add_apply,at_col]
    split <;> abel
  simp only [IntervalBits.frame,he,Equiv.coe_addLeft]
  rfl

theorem trial_mean (I : SetC) (s : Ks) (v y : Y) (F : Raw) :
    (𝔼 w : Y, run (fresh k) s (0,v + mix I w y) F) = trial k I s (v + y) F := by
  simp only [formula,trial]
  rw [← NativeSpread.finite_swap]
  have h (e : Y) :
      (𝔼 w : Y, μ (ac F) s (v + mix I w y + e)) =
        Sketch.Rectangle.observe s (v + y + e) (rawResponse F) I := by
    simpa only [add_right_comm v _ e] using draw k I s (v + e) y F
  simp_rw [h]

def Flat (I : SetC) (s : Ks) (F : VFun) :=
  ∀ d : Y, (∀ j ∈ I, d j = 0) → ∀ v : Y, μ F s (v + Step • d) = μ F s v

theorem masked (I : SetC) (s : Ks) (v : Y) (F : Raw) (h : Flat k I s (ac F)) (u : Y) :
    run (fresh k) s (0,v + low k u) F = run (fresh k) s (0,v + mix I u (low k u)) F := by
  obtain ⟨d,hd,he⟩ := displacement k I u
  rw [formula,formula,he]
  have ht (e : Y) : v + (low k u + Step • d) + e = v + low k u + e + Step • d := by abel
  simp only [ht,h d hd]

theorem equals (I : SetC) (s : Ks) (v : Y) (F : Raw) (h : Flat k I s (ac F)) :
    changed k s v F = retained k I s v F := by
  simp only [changed,masked k I s v F h]
  rw [independent k I (fun y ↦ run (fresh k) s (0,v + y) F),Finset.expect_comm]
  simp only [retained,trial_mean]

theorem middle (I : SetC) (s : Ks) (F : Raw) :
    (𝔼 v : Y, trial k I s v F) = idealScore F := by
  have he (v : Y) : trial k I s v F = 𝔼 w : Y, run (fresh k) s (0,v + mix I w 0) F := by
    rw [trial_mean,add_zero]
  simp only [he]
  rw [Finset.expect_comm]
  have hu (w : Y) : (𝔼 v : Y, run (fresh k) s (0,v + mix I w 0) F) = idealScore F := by
    have ht := NativePublic.all_random (fresh k) s (0,mix I w 0) F
    simpa only [Prod.mk_add_mk,zero_add] using ht
  simp only [hu,Finset.expect_const Finset.univ_nonempty]

end

end FormalProof4FHE.LWE.GSWOneCircular.FreeColumns
