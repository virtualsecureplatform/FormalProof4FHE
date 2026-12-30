import FormalProof4FHE.LWE.GSWOneCircularGroupPadQueries

/-! # Privacy of the pad with the plaintext visible -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open SparseClique (shift)

open Tangent.Clique.Direct

open StoredPad (pad)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates
open StoredParity.Circuit.Correction.Worst.Padding

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k

def support (s : Ks) := Finset.univ.filter (fun i ↦ s i = true)

theorem pad_eq (x s : Ks) : pad k s x = support k (shift x s) := by
  ext i
  rw [StoredPad.message]
  cases hs : s i <;> cases hx : x i <;> simp [support,shift,hs,hx]

def Permits (p l : ℕ) (D : Joint) :=
  ∃ t, t ≤ N ∧ aux k ≤ (p+1)*(N-t) ∧ Queries l t (D ∘ support k)

theorem permits {p l : ℕ} {D : Joint} (h : Permits k p l D) (x : Ks) :
    Reads k p l (fun s ↦ D (pad k s x)) := by
  obtain ⟨t,ht,hn,hq⟩ := h
  refine ⟨N-t,hn,?_⟩
  simp only [pad_eq]
  exact decision hq (H := shift x)
    (fun i ↦ Or.inr ⟨i,x i,fun s ↦ Bool.xor_comm _ _⟩) (by omega)

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem plaintext (hl : regular) (p : ℕ) (P L : Polynomial ℕ) (D : PadDisclosure.Readers)
    (hd : ∀ᶠ i in atTop, ∀ x, StoredPad.Fits i (D i x) (P.eval i))
    (hq : ∀ᶠ i in atTop, ∀ x, Permits i p (L.eval i) (D i x)) :
    negligible (fun i ↦ ENNReal.ofReal (PadDisclosure.revealed i (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform hl p P L
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [hd,hq,hε] with i hi hu hx
  exact ENNReal.ofReal_le_ofReal (hx.2 (D i) (fun x ↦ permits i (hu x) x) hi)

theorem near (hl : regular) (p : ℕ) (P L : Polynomial ℕ) (D : StoredPad.Tests)
    (hd : StoredPad.Admissible P D) (hq : ∀ᶠ i in atTop, Permits i p (L.eval i) (D i)) :
    StoredPad.Near D := by
  unfold StoredPad.Near
  simp only [PadDisclosure.forget]
  exact plaintext hl p P L (fun i _ ↦ D i) (Eventually.of_forall fun i _ ↦ hd i)
    (hq.mono fun _ hi _ ↦ hi)

theorem secure (hl : regular) (p : ℕ) (P L : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hq : ∀ᶠ i in atTop, Permits i p (L.eval i) (StoredPad.read i (F i))) :
    DigitSlice.Secure noise F :=
  (StoredPad.compiled hl P F hf).mpr (near hl p (NativeFlip.cost P) L _
    (fun i ↦ StoredPad.build i P (hf i)) hq)

theorem family (hl : regular) :
    Operational.Reusable noise ∧
      ∀ (p : ℕ) (P L : Polynomial ℕ) (F : Observers), Small F P →
        (∀ᶠ i in atTop, Permits i p (L.eval i) (StoredPad.read i (F i))) →
        DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupPad
