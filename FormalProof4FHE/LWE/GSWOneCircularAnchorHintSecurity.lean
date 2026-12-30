import FormalProof4FHE.LWE.GSWOneCircularAnchorHintCoordinates

/-! # Using just the relative vertex hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AnchorHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (cut)
open SignedError (symmetric)

open SingleHint (answer decode)

open VertexPad (aligned)

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Test" => Table k → ProbComp Bool
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

variable (i : Fin (aux k))
local notation "CodeAt" => Code k i
local notation "Reader" => Code k i → Table k → ProbComp Bool

def relative (D : Reader) : Joint := fun h ↦ D (encode k i h)

theorem genuine (D : Reader) :
    VertexPad.real k (relative k i D) =
      𝔼 a : CodeAt, score quad (D a ∘ (decode k (cut k a.val)).symm) := by
  rw [VertexPad.law,← codes]
  simp only [aligned,relative,unchanged]

theorem independent (D : Reader) :
    VertexPad.blind k (relative k i D) =
      𝔼 a : CodeAt, 𝔼 x, 𝔼 s, answer k s (cut k x) (D a) := by
  rw [← codes]
  rfl

def Relative (D : Joint) := ∀ j : I, ∃ A, D = relative k j A

theorem reads (F : Test) : Relative k (VertexPad.read k F) := by
  intro j
  refine ⟨fun a ↦ VertexPad.read k F a.val,?_⟩
  funext h
  simp only [VertexPad.read,relative,unchanged]

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

def Private := ∀ (P : Polynomial ℕ) (D : VertexPad.Tests), VertexPad.Admissible P D →
  (∀ i, Relative i (D i)) → VertexPad.Near D

theorem private_iff (hl : regular) : VertexPad.Private ↔ Private := by
  refine ⟨fun hs P D hd _ ↦ hs P D hd,fun hs ↦ ?_⟩
  apply (VertexPad.private_iff hl).mp
  intro P F hf
  apply (VertexPad.selected hl P F hf).mpr
  exact hs (FirstMask.budget P) _ (fun i ↦ VertexPad.build i P (hf i)) (fun i ↦ reads i _)

theorem full_iff (hl : regular) : Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
    let D := fun i ↦ VertexPad.read i (IntervalTriangle.observer i (F i))
    (∀ i, Relative i (D i)) ∧ VertexPad.Near D := by
  rw [VertexPad.full_iff hl]
  exact ⟨fun hs P F hf ↦ ⟨fun i ↦ reads i _,hs P F hf⟩,fun hs P F hf ↦ (hs P F hf).2⟩

theorem family (hl : regular) (h : Private) : Operational.Reusable noise ∧ Full :=
  ⟨Operational.interval_correct,VertexPad.sufficient hl ((private_iff hl).mpr h)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AnchorHint
