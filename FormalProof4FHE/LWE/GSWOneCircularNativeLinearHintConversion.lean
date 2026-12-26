import FormalProof4FHE.LWE.GSWOneCircularNativeCoupledGates
import FormalProof4FHE.LWE.GSWOneCircularNativePublicFamily
import FormalProof4FHE.LWE.GSWOneCircularNativePadGame
import FormalProof4FHE.LWE.GSWOneCircularNativeHoldDelay

/-! # Preparing the full GSW key from two linear LWE batches -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLinearHint

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open NativeCoupled (mirror layout unwrap unfoldMask response sample common independent)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open Sketch (accept)
open Extrapolate (score)

/-! ## The public offsets in a pair of linear LWE batches -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Q" => ZMod (modulus k)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Tag" => stamp (native k) (publicSamples k)

open NativePad (mark message markBatch mark_stamp field)

/-- The public matrix for one row of the gadget. This depends only on the parameters. -/
def coeffs (r : Option (Fin N)) : Mask :=
  Matrix.of fun j ↦ mark k (fun i d ↦ if j = i then (2:Q)^d.val else 0) r

def offset : Box := fun r ↦ coeffs k (some r)

theorem coeffs_eval (s : K) (r : Option (Fin N)) :
    binaryEmbed s ᵥ* coeffs k r = mark k (message k s) r := by
  funext c
  simp only [coeffs,vecMul,dotProduct,of_apply,mark,message]
  cases field k c with
  | none => simp
  | some v =>
    obtain ⟨i,u,d⟩ := v
    by_cases h : Fin.cases none some u = r <;> simp [h]

theorem stamp_body (s : K) : binaryEmbed s ᵥ* coeffs k none = (Tag s).2 := by
  rw [← mark_stamp,coeffs_eval]
  rfl

theorem stamp_mask (s : K) : times (offset k) s = (Tag s).1 := by
  rw [← mark_stamp]
  ext i c
  exact congrFun (coeffs_eval k s (some i)) c

end

/-! ## One mask subtraction cancels the transposed linear contributions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Tag" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "takeNoise" => ProbComp.sampleIID (count k) (fresh k)

/-- Public conversion. Only the masks in the first row and the two sets of
linear responses are needed. The matrix interior is available to the observer. -/
def combine (X Y : Batch) (z : Body) : Obs :=
  ((unfoldMask X.1).1 + (unwrap Y.2).1 - (unwrap X.2).1 - coeffs k none,
    (unwrap X.2).2 + z)

def test (d : offer) : NativeCoupled.Test k :=
  fun p ↦ takeNoise >>= fun z ↦ d (save (combine k p.1 p.2 z))

def translate (T : Box) (s : K) (e f : Long) : Mask :=
  transposed T s - times T s + ((unwrap f).1 - (unwrap e).1) - coeffs k none

def error (s : K) (e f : Long) : Body :=
  (unwrap e).2 - binaryEmbed s ᵥ* ((unwrap f).1 - (unwrap e).1)

theorem translate_inner (T : Box) (s : K) (e f : Long) :
    binaryEmbed s ᵥ* translate k T s e f =
      binaryEmbed s ᵥ* ((unwrap f).1 - (unwrap e).1) - (Tag s).2 := by
  rw [translate,vecMul_sub,vecMul_add,vecMul_sub,exchange,stamp_body,sub_self,zero_add]

theorem converted (T : Box) (s : K) (A B : Mask) (e f : Long) (z : Body) :
    combine k (response T A s e) (response (mirror (offset k) T) B s f) z =
      let X := A + translate k T s e f
      (X,binaryEmbed s ᵥ* X + error k s e f + z) + Tag s := by
  dsimp only [combine,response]
  rw [NativeCoupled.expose,NativeCoupled.linear,NativeCoupled.linear]
  apply Prod.ext
  · simp only [Prod.fst_add,NativeCoupled.form,NativeCoupled.mirror_times,
      stamp_mask,translate]
    abel
  simp only [Prod.snd_add,NativeCoupled.form,vecMul_add,translate_inner,error]
  abel

end

/-! ## Translation cost of the three independent error contributions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => Bits (dimension k)
local notation "L" => (dimension k+1)*count k
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "noise" => ProbComp.sampleIID ((dimension k+1)*count k) (medium k)

open TFHE.NoiseBounds
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "mag" => LatticeCrypto.centeredRepr

def allowance := (1 + N*2)*GSWOneCircular.weight k

noncomputable def rate : ℝ :=
  Reduction.loss M (wideRadius k) (retries k) (allowance k)

theorem rate_small : negligible (fun i ↦ ENNReal.ofReal (rate i)) := by
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible allowance (1 + size*2)
  intro i
  apply Nat.mul_le_mul
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,size_eq]
    exact Nat.le_succ _
  exact Nat.le_add_left _ _

theorem component (hk : 4 ≤ k) (e : Long) (he : e ∈ support noise) (j : Fin L) :
    (mag (e j)).natAbs ≤ GSWOneCircular.weight k := by
  refine (NativeExtend.medium_bound k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)).trans ?_
  unfold radius GSWOneCircular.weight scale
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.le_sub_iff_add_le (by nlinarith)]; nlinarith)

theorem error_bound (hk : 4 ≤ k) (s : K) (e f : Long)
    (he : e ∈ support noise) (hf : f ∈ support noise) (c : Col) :
    (mag (error k s e f c)).natAbs ≤ allowance k := by
  rw [error,Pi.sub_apply,allowance,add_mul,one_mul,mul_assoc,two_mul]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    (component k hk e he _) (HelperEntropy.inner_bound s _ _ ?_ c))
  intro i u
  rw [Matrix.sub_apply]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    (component k hk f hf _) (component k hk e he _))

end

/-! ## The common secret produces the original stored key up to negligible noise cost -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Tag" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "noise" => ProbComp.sampleIID ((dimension k+1)*count k) (medium k)

open NativeBias (uniform_average iid_average)
open BoundedMoment StoredParity.Circuit.Correction

theorem trial (hk : 4 ≤ k) (d : offer) (s : K) (A B : Mask) (T : Box)
    (e f : Long) (he : e ∈ support noise) (hf : f ∈ support noise) :
    |accept (test k d (response T A s e,response (mirror (offset k) T) B s f)) -
      NativePad.freshAt k d s s (A + translate k T s e f)| ≤ rate k := by
  let X := A + translate k T s e f
  have hh := Affine.Lossy.flood (wideRadius k) (retries k) (allowance k)
    (binaryEmbed s ᵥ* X) (error k s e f) (error_bound k hk s e f he hf)
    (fun y ↦ d (save ((X,y) + Tag s)))
  simp only [Sketch.accept,test,converted,NativePad.freshAt,NativePad.encode]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

theorem batch_bound (hk : 4 ≤ k) (d : offer) (s : K) (B : Mask) (T : Box)
    (f : Long) (hf : f ∈ support noise) :
    |(𝔼 A : Mask, expectation noise fun e ↦
      accept (test k d (response T A s e,response (mirror (offset k) T) B s f))) -
      observe k d s s| ≤ rate k := by
  rw [← HelperEntropy.exchange,← expectation_const noise (observe k d s s)]
  refine iid_average _ _ _ fun e he ↦ ?_
  rw [NativePad.fresh_eq]
  have hu (F : Mask → ℝ) : (𝔼 A, F A) = 𝔼 A, F (A + translate k T s e f) :=
    (Fintype.expect_equiv (Equiv.addRight (translate k T s e f)) _ F (fun _ ↦ rfl)).symm
  rw [hu (NativePad.freshAt k d s s)]
  exact uniform_average _ _ fun A ↦ trial k hk d s A B T e f he hf

theorem given (hk : 4 ≤ k) (d : offer) (s : K) :
    |sample (medium k) (offset k) (test k d) s s - observe k d s s| ≤ rate k := by
  unfold sample
  rw [← Finset.expect_const (ι := (Mask)) Finset.univ_nonempty (observe k d s s)]
  refine uniform_average _ _ fun B ↦ ?_
  rw [← expectation_const noise (observe k d s s)]
  refine iid_average _ _ _ fun f hf ↦ ?_
  rw [← Finset.expect_const (ι := (Box)) Finset.univ_nonempty (observe k d s s)]
  exact uniform_average _ _ fun T ↦ batch_bound k hk d s B T f hf

theorem compare_real (hk : 4 ≤ k) (d : offer) :
    |common k (offset k) (test k d) -
      score (GSWOneCircular.real g N pub (fresh k)) d| ≤ rate k := by
  rw [NativePublic.real_eq]
  refine uniform_average _ _ fun s ↦ ?_
  have h := given k hk d s
  rw [Worst.PublicRelation.Lifted.observe_mark] at h
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLinearHint
