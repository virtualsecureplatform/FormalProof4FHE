import FormalProof4FHE.LWE.GSWOneCircularSingleOrbitTransport

/-! # An equivalent comparison on two views separated by one public bit -/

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

section

local notation "Vec" k:arg => Bits (dimension k)
local notation "emptyAt" k:arg => (fun _ : Fin (dimension k) ↦ false)

variable (x : ∀ i, Vec i)

def SmallPair (V : Views) :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal |pair i (V i) (D i) (emptyAt i) (x i)|)

theorem of_hidden {Z : Marks} (h : NativeConditional.Secure Z)
    (hx : ∀ i, emptyAt i ≠ x i) :
    SmallPair x (fun i ↦ actual i (Z i)) := by
  intro P D hd
  refine negligible_of_le ?_ (ShortOrbit.paired (fun i ↦ emptyAt i) x h P D hd)
  intro i
  exact ENNReal.ofReal_le_ofReal (ShortOrbit.decorrelate i (Z i) _ _ _ (hx i))

theorem ordinary (hl : Hard dimension) (hx : ∀ i, emptyAt i ≠ x i) :
    SmallPair x (fun i ↦ actual i 0) :=
  of_hidden x (NativeConditional.zero_secure hl) hx

theorem small_change (h : SmallPair x key) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |change i (D i) (emptyAt i) (x i)|) := by
  let T := fun i ↦ NativeHalf.flip i (NativePublic.first i) (D i)
  have ht : Small T (queryPoly P) := fun i ↦ NativeShift.shifted_gates i P _ (hd i) _
  have hinv (Q : Polynomial ℕ) (F : ∀ i, ViewObserver i) (hf : Small F Q) :=
    h (Q+1) (fun i ↦ invert i (F i)) (fun i ↦ ShortOrbit.invert_size i Q _ (hf i))
  have hb := negligible_ofReal_add (negligible_ofReal_add (h P D hd) (hinv P D hd))
    (negligible_ofReal_add (h _ T ht) (hinv _ T ht))
  refine negligible_of_le ?_ hb
  intro i
  unfold change
  exact ENNReal.ofReal_le_ofReal
    ((abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _)))

theorem circular (hl : Hard dimension) (hx : ∀ i, emptyAt i ≠ x i)
    (h : SmallPair x key) : Circular := by
  apply (NativeHalf.circular_iff_first hl).mpr
  intro P D hd
  have ht := small_change x h (SparseFlip.budget P) (fun i ↦ randomize i (D i))
    (fun i ↦ SparseFlip.random_gates i P _ (hd i))
  refine negligible_of_le ?_ (negligible_ofReal_add ht
    (negligible_ofReal_add SparseFlip.small_loss SparseFlip.small_loss))
  exact fun i ↦ ENNReal.ofReal_le_ofReal (finite i (D i) _ (hx i))

theorem circular_iff (hl : Hard dimension) (hx : ∀ i, emptyAt i ≠ x i) :
    Circular ↔ SmallPair x key :=
  ⟨fun h ↦ of_hidden x ((NativeConditional.circular_iff hl).mp h) hx,circular x hl hx⟩

theorem first (hl : Hard dimension) :
    Circular ↔ SmallPair ShortOrbit.left key :=
  circular_iff _ hl (fun i ↦ (ShortOrbit.two_rows i).1)

theorem zero_key (hl : Hard dimension) :
    SmallPair ShortOrbit.left (fun i ↦ actual i 0) :=
  ordinary _ hl (fun i ↦ (ShortOrbit.two_rows i).1)

end

end FormalProof4FHE.LWE.GSWOneCircular.SingleOrbit
