import FormalProof4FHE.LWE.GSWOneCircularErasedRowsScale
import FormalProof4FHE.LWE.GSWOneCircularHiddenDigitsSecurity

/-! # Uniform upper and lower bounds on fresh tests -/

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

/-! ## Upper mask or response bits that absorb a whole vector of shifts -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Y" => Affine.Body k

local notation "W" => width k
local notation "Q" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "VFun" => HelperEntropy.Observation k → ℝ
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "μ" => IntervalBits.mass k
local notation "Step" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)
local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)

def Flat (s : Ks) (F : VFun) :=
  ∀ v w : Y, μ F s (v + Step • w) = μ F s v

theorem multiple (s : Ks) (F : VFun) (c : Col) (h : Covered k F s c (cutoff k))
    (a : Q) (v : Y) :
    μ F s (v + Pi.single c (Step * a)) = μ F s v := by
  have hl : cutoff k ≤ W := Nat.sub_le _ _
  have he (m : ℕ) : μ F s (v + Pi.single c (Step * (m : Q))) = μ F s v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,Pi.single_add,← add_assoc]
      exact (IntervalBits.cancel k s c hl F h _).trans ih
  simpa only [ZMod.natCast_zmod_val] using he a.val

theorem flat (s : Ks) (F : VFun) (h : ∀ c, Covered k F s c (cutoff k)) :
    Flat k s F := by
  intro v w
  have he (T : Finset Col) :
      μ F s (v + ∑ c ∈ T, Pi.single c (Step * w c)) = μ F s v := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert c T hc ih =>
      rw [Finset.sum_insert hc,add_comm (Pi.single _ _),← add_assoc,multiple k s F c (h c),ih]
  have hh : (∑ c, Pi.single c (Step * w c)) = Step • w := by
    funext c
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hh,he]

theorem sum {J : Type} [Fintype J] (s : Ks) (f : J → VFun)
    (h : ∀ j, Flat k s (f j)) :
    Flat k s (fun X ↦ ∑ j, f j X) := by
  intro v w
  simp only [IntervalBits.mass,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ h j v w

theorem formula (s : Ks) (Z : Obs) (F : Raw) :
    run (fresh k) s Z F =
      expectation Tape (fun e ↦ μ (ac F) s (e + NativeParity.offset s Z)) := by
  rw [NativeParity.offset_run]
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,IntervalBits.mass,
    IntervalBits.frame,NativeParity.accept,Prod.mk_add_mk,add_zero,add_assoc,HelperEntropy.exchange]

theorem move (s : Ks) (Z : Obs) (F : Raw) (h : Flat k s (ac F)) (w : Y) :
    run (fresh k) s ((0,Step • w) + Z) F = run (fresh k) s Z F := by
  have hf : NativeParity.offset s ((0,Step • w) + Z) = NativeParity.offset s Z + Step • w := by
    rw [NativeMeasure.offset_add,add_comm]
    simp [NativeParity.offset]
  rw [formula,formula,hf]
  simp only [← add_assoc,h _ w]

theorem uniform (s : Ks) (Z : Obs) (F : Raw) (h : Flat k s (ac F)) :
    |run (fresh k) s Z F - idealScore F| ≤ penalty k := by
  have hpos : 0 < GSWOneCircular.weight k := Nat.two_pow_pos _
  have he := NativeMeasure.randomize (wideRadius k) (retries k) (GSWOneCircular.weight k)
    s Z F (GSWOneCircular.weight k) (by positivity) (by simp)
  have ht : ((GSWOneCircular.weight k : ℤ) : Q) = Step := by
    rw [Int.cast_natCast,GSWOneCircular.weight,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  change |(𝔼 v : Y, run (fresh k) s ((0,((GSWOneCircular.weight k : ℤ) : Q) • v) + Z) F)
    - idealScore F| ≤ penalty k at he
  simpa only [ht,move k s Z F h,Finset.expect_const Finset.univ_nonempty] using he

end

/-! ## Testing both bounds on an independent uniform input -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Obs" => HelperEntropy.Observation k

local notation "realView" => GSWOneCircular.real (native k) N (publicSamples k) (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N (publicSamples k) (fresh k)
local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

theorem mono (s : Ks) (Z : Obs) {F G : Raw} (h : ∀ X, ac F X ≤ ac G X) :
    run (fresh k) s Z F ≤ run (fresh k) s Z G := by
  rw [formula,formula]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun _ _ ↦ h _) ENNReal.toReal_nonneg

theorem average (F : Raw) : idealScore F = 𝔼 X : Obs, ac F X := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,NativeParity.accept]

/-- Only the mean width of these bounds on independent data enters the estimate. -/
def Bounds (s : Ks) (F : Raw) (err : ℝ) :=
  ∃ L H : Raw, Flat k s (ac L) ∧ Flat k s (ac H) ∧
    (∀ X, ac L X ≤ ac F X ∧ ac F X ≤ ac H X) ∧
    (𝔼 X : Obs, (ac H X - ac L X)) ≤ err

theorem one {s : Ks} {F : Raw} {err : ℝ} (h : Bounds k s F err) (Z Z' : Obs) :
    run (fresh k) s Z F - run (fresh k) s Z' F ≤ err + (penalty k + penalty k) := by
  obtain ⟨L,H,hl,hh,hle,he⟩ := h
  rw [Finset.expect_sub_distrib,← average,← average] at he
  have ha := (mono k s Z (F := F) (G := H) fun X ↦ (hle X).2)
  have hb := (mono k s Z' (F := L) (G := F) fun X ↦ (hle X).1)
  have hu := (abs_le.mp (uniform k s Z H hh)).2
  have hv := (abs_le.mp (uniform k s Z' L hl)).1
  linarith only [ha,hb,hu,hv,he]

theorem comparison (F : (Ks) → Raw) (Z Z' : Label) (err : (Ks) → ℝ)
    (h : ∀ s, Bounds k s (F s) (err s)) :
    (𝔼 s, |run (fresh k) s (Z s) (F s) - run (fresh k) s (Z' s) (F s)|) ≤
      (𝔼 s, err s) + (penalty k + penalty k) := by
  calc
    _ ≤ 𝔼 s, (err s + (penalty k + penalty k)) := Finset.expect_le_expect fun s _ ↦
      abs_sub_le_iff.mpr ⟨one k (h s) _ _,one k (h s) _ _⟩
    _ = _ := by rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

theorem finite (D : offer) (err : (Ks) → ℝ)
    (h : ∀ s, Bounds k s (rawTest D) (err s)) :
    adv k D ≤ (𝔼 s, err s) + (penalty k + penalty k) := by
  change |score realView D - score zeroView D| ≤ _
  rw [← NativeMeasure.real_law,← NativeMeasure.zero_law,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (comparison k (fun _ ↦ rawTest D)
    (NativeMeasure.self k) 0 err h)

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformCover
