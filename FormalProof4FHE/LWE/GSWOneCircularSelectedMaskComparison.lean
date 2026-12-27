import FormalProof4FHE.LWE.GSWOneCircularSelectedOrbitEquivalence
import FormalProof4FHE.LWE.GSWOneCircularBlockChoicePositions

/-! # An equivalent moment that leaves every response unchanged -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SelectedMask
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

/-! ## Leaving all response words unchanged -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "tweak" => NativeHalf.flip k (NativePublic.first k)

variable {J : Type} [Fintype J] (p : J → Bits (dimension k))
local notation "a₀" => publicColumn (native k) (n := dimension k)
  (p := publicSamples k) (NativePublic.first k)
local notation "hi" => ((modulus k / 2 : ℕ) : ZMod (modulus k))

/-- Only a mask shift is used in the squared statistic. -/
noncomputable def mass (V : Seen) (D : offer) :=
  second k p V (rotate k p D false)

theorem adjustment (x : Ks) :
    (adjust k x false).2 = 0 := by
  simp [adjust,NativeMeasure.slide,NativeMeasure.check]

theorem mask (x : Ks) (i : Fin N) (c : Fin (count k)) :
    (adjust k x false).1 i c = if x i ∧ c = a₀ then hi else 0 := by
  by_cases hc : c = a₀
  · subst c
    cases hx : x i <;> simp [adjust,NativeMeasure.slide,NativeMeasure.check,binaryEmbed,hx]
  simp [adjust,NativeMeasure.slide,NativeMeasure.check,hc]

theorem order (x : Ks) :
    adjust k x false + bump a₀ hi = adjust k x true := by
  apply Prod.ext
  · exact add_zero (adjust k x false).1
  simp [adjust,NativeMeasure.slide,NativeMeasure.check,bump]

omit [Fintype J] in
theorem rotate_flip (D : offer) : rotate k p D true = rotate k p (tweak D) false := by
  funext i X
  simp only [rotate,rotations,applyBit,NativeShift.shifted,NativeHalf.flip,unpack,
    readView_storeTranscript,add_assoc,order]

theorem both (V : Seen) (D : offer) :
    SelectedOrbit.contrast k p V D ≤ 2 * (mass k p V D + mass k p V (tweak D)) := by
  refine (SelectedOrbit.contrast_le k p V D).trans_eq ?_
  rw [rotate_flip]
  rfl

end

/-! ## An equivalent moment using just the mask -/

section

variable {J : ℕ → Type} [∀ i, Fintype (J i)] (p : ∀ i, J i → Bits (dimension i))

def Secure (V : Views) := ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (mass i (p i) (V i) (D i)))

theorem of_hidden {Z : Marks} (h : SelectedOrbit.Hidden p Z) :
    Secure p (fun i ↦ actual i (Z i)) := by
  intro P D hd
  exact h (queryPoly P) (fun i ↦ rotate i (p i) (D i) false)
    (fun i x ↦ apply_budget i P (p i x) _ (hd i) false)

theorem both_secure {V : Views} (h : Secure p V) : SelectedOrbit.Secure p V := by
  intro P D hd
  have hm := h (queryPoly P) (fun i ↦ NativeHalf.flip i (NativePublic.first i) (D i))
    (fun i ↦ NativeShift.shifted_gates i P _ (hd i) _)
  refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add (h P D hd) hm))
  intro i
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (both i _ _ _)

variable [∀ i, Nonempty (J i)]

theorem zero_secure (hl : Hard dimension) (hp : SelectedOrbit.Sparse p) :
    Secure p (fun i ↦ actual i 0) :=
  of_hidden p (SelectedOrbit.hidden p hp (NativeConditional.zero_secure hl))

theorem circular_of_secure (hl : Hard dimension) (h : Secure p key) : Circular :=
  SelectedOrbit.circular_of_secure p hl (both_secure p h)

theorem circular_iff (hl : Hard dimension) (hp : SelectedOrbit.Sparse p) :
    Circular ↔ Secure p key :=
  ⟨fun h ↦ of_hidden p ((SelectedOrbit.circular_iff_hidden p hl hp).mp h),
    circular_of_secure p hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SelectedMask
