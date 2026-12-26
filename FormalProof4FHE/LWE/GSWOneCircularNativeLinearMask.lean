import FormalProof4FHE.LWE.GSWOneCircularNativeRoundingGates

/-! # Affine offsets in the rounded and ordinary experiments -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLinear
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)
open NativeRounding

/-! ## Affine shifts before rounding the responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Secret k
local notation "sMask" => Matrix (Fin N) (Fin M) (ZMod (radixSize k))
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)

def offset (s : Ks) (z : SmallBatch) : SmallBatch :=
  (z.1,z.2 - reducedSignal k s)

noncomputable def noisy (f : Fn) (s : Ks) (z : SmallBatch) :=
  compact k (NativeRounding.add k f (offset k s z)) s

/-- Given the displayed mask T = A + z.1, the unrounded body is the
ordinary inner product at T, plus z.2 minus the inner product at z.1. -/
noncomputable def affine (f : Fn) (s : Ks) (z : SmallBatch) :=
  (𝔼 A : sMask, yes (f (A + z.1,gridBody k (binaryEmbed s ᵥ* A + z.2)))) -
    reference k f

theorem mask_reference (f : Fn) (p : sMask) :
    reference k (NativeRounding.add k f (p,0)) = reference k f := by
  refine Fintype.expect_equiv (Equiv.addRight p) _ _ ?_
  intro A
  simp [NativeRounding.add]

theorem move_phase (s : Ks) (i : pivot) (hi : s i = true) (z : SmallBatch) (A : sMask) :
    phaseLow k s (A + Sketch.patch i (z.2 - reducedSignal k s)) = binaryEmbed s ᵥ* A + z.2 := by
  rw [phase_add,ite_eq_left hi,phaseLow]
  abel

def lift (s : Ks) (i : pivot) (z : SmallBatch) : sMask :=
  z.1 - Sketch.patch i (z.2 - reducedSignal k s)

theorem mask_response (f : Fn) (s : Ks) (i : pivot) (hi : s i = true) (z : SmallBatch) :
    affine k f s z = response k (NativeRounding.add k f (lift k s i z,0)) s := by
  rw [affine,response,mask_reference]
  refine congrArg (· - _) ?_
  refine Fintype.expect_equiv (Equiv.addRight (Sketch.patch i (z.2 - reducedSignal k s))) _ _ ?_
  intro A
  simp only [NativeRounding.add,roundedKey,Equiv.coe_addRight,Prod.mk_add_mk,
    move_phase k s i hi,add_zero,lift]
  congr 3
  abel

theorem noisy_mask (f : Fn) (s : Ks) (i : pivot) (hi : s i = true) (z : SmallBatch) :
    noisy k f s z = compact k (NativeRounding.add k f (lift k s i z,0)) s := by
  rw [noisy,compact,compact]
  simp only [NativeRounding.add,addRight (fun X ↦ yes (f X))]
  refine congrArg (· - _) ?_
  simp only [prob,dyadicKey,Span.bind_E,expectation_pure,avg]
  refine Fintype.expect_equiv (Equiv.addRight (Sketch.patch i (z.2 - reducedSignal k s))) _ _ ?_
  intro A
  refine Finset.expect_congr rfl ?_
  intro a _
  simp only [NativeRounding.add,Equiv.coe_addRight,offset,Prod.mk_add_mk,
    move_phase k s i hi,add_zero,lift]
  rw [phaseLow]
  congr 3 <;> abel

theorem mask_undither (f : Fn) (i : pivot) (p : sMask) :
    NativeRounding.add k (f ∘ undither k i) (p,0) =
      NativeRounding.add k f (p,0) ∘ undither k i := by
  funext X
  simp only [NativeRounding.add,Function.comp_apply,undither,Prod.fst_add,Prod.snd_add,add_zero,
    Prod.mk_add_mk]
  congr 1
  congr 1
  abel

theorem round (hk : 1 ≤ k) (f : Fn) (s : Ks) (i : pivot) (hi : s i = true) (z : SmallBatch) :
    affine k f s z = noisy k (f ∘ undither k i) s z := by
  rw [mask_response k f s i hi z,noisy_mask k _ s i hi z,mask_undither,response_down k hk _ s i hi]

end

/-! ## From a stored ordinary sample to the smaller modulus -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Secret k
local notation "Ref" => Batch k
local notation "pub" => publicSamples k
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "oldMask" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "oldBody" => Fin (count k) → ZMod (modulus k)
local notation "tap" f:arg => (fun x ↦ (pure (f x) : ProbComp Bool))

local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "φ" t:arg => GSWBinaryRandomization.signal gshape gwt (binaryEmbed t)
local notation "Usual" => NativeHints.translated k

theorem after_clear (s : Ks) (z : SmallBatch) (A : oldMask) (e : oldBody) :
    shrink k (removeParts k s {none} (A,binaryEmbed s ᵥ* A + φ s + e)) + offset k s z =
      shrink k ((A,binaryEmbed s ᵥ* A + e) + liftSmall k z) := by
  rw [down_shift]
  refine Prod.ext rfl ?_
  funext j
  simp only [shrink,removeParts, Finset.sum_singleton,carryPart,offset,Prod.snd_add,
    Function.comp_apply, Pi.add_apply, Pi.sub_apply]
  rw [show (binaryEmbed s ᵥ* A) j + (φ s) j + e j -
        ((φ s) j - upWord k (reducedSignal k s j)) =
        (binaryEmbed s ᵥ* A) j + e j + upWord k (reducedSignal k s j) by abel,down_add_up]
  abel

noncomputable def original (f : Fn) (s : Ks) (z : SmallBatch) :=
  score (Usual s (liftSmall k z)) (tap (f ∘ readSmall k)) -
    score idealView (tap (f ∘ readSmall k))

def checked (s : Ks) (f : Fn) (z : SmallBatch) (X : Ref) :=
  f (shrink k X + offset k s z) = true

theorem checked_rate (f : Fn) (s : Ks) (z : SmallBatch) :
    partRate k s (checked k s f z) {none} = score (Usual s (liftSmall k z))
      (tap (f ∘ readSmall k)) := by
  rw [score_eq]
  simp only [prob,partRate,NativeHints.translated,Tangent.Twin.fixed,expectation_map,
    fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,
    readSmall,unpack,Function.comp_def,readView_storeTranscript]
  apply congrArg (expectation _)
  funext A
  apply congrArg (expectation _)
  funext e
  unfold checked
  exact congrArg (fun X ↦ yes (f X)) (after_clear k s z A e)

theorem reduced_ideal (f : Fn) (z : SmallBatch) :
    (𝔼 X : Ref, yes (f (shrink k X + z))) = score idealView (tap (f ∘ readSmall k)) := by
  rw [uniform_down_joint k (fun Y ↦ yes (f (Y + z))),
    NativeRounding.addRight (fun X ↦ yes (f X))]
  simp only [score_eq,prob,GSWOneCircular.ideal,expectation_map,avg,Function.comp_def,
    readSmall,unpack,readView_storeTranscript]
  exact (uniform_down_joint k (fun Y ↦ yes (f Y))).symm

theorem full_raw (f : Fn) (s : Ks) (z : SmallBatch) :
    full k (NativeRounding.add k f (offset k s z) ∘ readSmall k) s =
      partRate k s (checked k s f z) ∅ - score idealView (tap (f ∘ readSmall k)) := by
  simp only [full,prob,Function.comp_def,NativeRounding.add,readSmall,unpack,
    readView_storeTranscript,partRate,removeParts,Finset.sum_empty,sub_zero,Prod.mk.eta]
  exact congrArg (_ - ·) (reduced_ideal k f _)

theorem linear_cost (f : Fn) (s : Ks) (z : SmallBatch) :
    |noisy k f s z - original k f s z| ≤ NativeRounding.error k + slack k := by
  have ht := direct k (NativeRounding.add k f (offset k s z)) s
  rw [abs_sub_comm] at ht
  refine (abs_sub_le _ _ _).trans (add_le_add ht ?_)
  have he := part_distance k s (checked k s f z) {none}
  rw [checked_rate,Finset.card_singleton,Nat.cast_one,one_mul] at he
  rw [full_raw,original,sub_sub_sub_cancel_right]
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLinear
