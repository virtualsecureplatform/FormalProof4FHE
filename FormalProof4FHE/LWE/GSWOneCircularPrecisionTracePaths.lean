import FormalProof4FHE.LWE.GSWOneCircularPrecisionSeriesTerms
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree
import FormalProof4FHE.LWE.GSWOneCircularDigitScheduleSecurity

/-! # Adaptive masks in the original fresh-key game -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (limit)
open NativeParity (offset)
open NativePatch (patch)

open PrecisionMass (Parts)
open PrecisionGates (Positions atPair heavy Avoids active_tag)
open NativeParity (accept)
open NativeLibrary (Free Sparse first library first_free)
open DigitSchedule (Cheap keep keep_size gates pieces partition pieces_bound)

/-! ## Choosing different bits on different accepting paths -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {b k L d : ℕ}
local notation "VSet" => Finset (Fin w × Fin n)

/-- The positions on a path with nonzero acceptance determine that
path's read set and its acceptance probability. -/
def Path (w b : ℕ) (j : Pos) (F : Test) : Prop :=
  ∃ V : Raw → Finset (Fin w × Fin n), ∀ X, accept F X ≠ 0 →
    (V X).card < b ∧ ∀ Y, X.2 = Y.2 →
    (∀ i c, c ≠ j → X.1 i c = Y.1 i c) →
    (∀ a i, (a,i) ∈ V X → (X.1 i j).val.testBit a.val = (Y.1 i j).val.testBit a.val) →
    V X = V Y ∧ accept F X = accept F Y

omit [NeZero q] in
theorem parts {j : Pos} {F : Test} (h : Path w b j F) : Parts w b d j F := by
  obtain ⟨V,h⟩ := h
  let I := {v : VSet // v.card < b}
  let g (i : I) (X : Raw) : ℝ := if V X = i.val then accept F X else 0
  have sum (X : Raw) : accept F X = ∑ i, g i X := by
    by_cases hx : accept F X = 0
    · simp [g,hx]
    let i : I := ⟨V X,(h X hx).1⟩
    rw [Finset.sum_eq_single i]
    · simp [g,i]
    · intro t _ ht
      have hn : V X ≠ t.val := fun he ↦ ht (Subtype.ext he.symm)
      simp [g,hn]
    · simp
  refine ⟨I,inferInstance,g,sum,?_,?_⟩
  · intro X
    have hn (i : I) : 0 ≤ g i X := by unfold g NativeParity.accept; split <;> positivity
    simp only [abs_of_nonneg (hn _),← sum X]
    refine le_trans (b := (1:ℝ)) ?_ (one_le_pow₀ (by norm_num))
    exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  intro i
  refine ⟨i.val,i.property,?_⟩
  have fixed (X Y : Raw) (hx : g i X ≠ 0) (hy : X.2 = Y.2)
      (hc : ∀ l c, c ≠ j → X.1 l c = Y.1 l c)
      (hr : ∀ a l, (a,l) ∈ i.val →
        (X.1 l j).val.testBit a.val = (Y.1 l j).val.testBit a.val) : g i X = g i Y := by
    have hi : V X = i.val := by by_contra hn; simp [g,hn] at hx
    have ha : accept F X ≠ 0 := by simpa [g,hi] using hx
    obtain ⟨he,he'⟩ := (h X ha).2 Y hy hc (by rwa [hi])
    simp only [g,he,he']
  intro X Y hy hc hr
  by_cases hx : g i X = 0
  · by_cases hy' : g i Y = 0
    · exact hx.trans hy'.symm
    exact (fixed Y X hy' hy.symm (fun l c h ↦ (hc l c h).symm)
      (fun a l h ↦ (hr a l h).symm)).symm
  exact fixed X Y hx hy hc hr

end

/-! ## Adaptive reads in the original game and on a selected block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k
local notation "Raw" => HelperEntropy.Observation k
local notation "VSet" => Positions (dimension k) (width k)
local notation "B" => PrecisionBudget.limit k
local notation "rawTest" f:arg => liftObserver (native k) (dimension k) (publicSamples k) f
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)

theorem original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, ∀ c, NativeParity.Control i c →
      Path (width i) (limit i) c (liftObserver (native i) (dimension i) (publicSamples i) (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply PrecisionSeries.original
  filter_upwards [hd] with i hi
  exact fun _ c hc ↦ parts (hi c hc)

/-- Only on acceptance, the masks read at a tagged column, together
with the other columns and all responses, determine the decision
and the record of reads. The record counts positions once per pair. -/
def Follows (f : view → Bool) (V : view → VSet) : Prop :=
  ∀ c u z, Label c = some (u,z) → ∀ X Y : Raw, f (save X) = true →
    X.2 = Y.2 → (∀ i j, j ≠ c → X.1 i j = Y.1 i j) →
    (∀ l i, (u,l,i) ∈ V (save X) →
      (X.1 i c).val.testBit l.val = (Y.1 i c).val.testBit l.val) →
    f (save Y) = true ∧ V (save X) = V (save Y)

variable {f : StoredParity.Circuit.View k → Bool}
  {V : StoredParity.Circuit.View k → Positions (dimension k) (width k)}

theorem path (A : Cells) (hf : Follows k f V)
    (ha : ∀ x, f x = true → Avoids k A (V x)) (s : Ks)
    (c : Col) (h : offset s (patch k A (binaryEmbed s)) c ≠ 0) :
    Path W B c (rawTest (tap f)) := by
  let U (X : Raw) : Finset (Fin W × Fin N) :=
    match Label c with
    | some (u,_) => atPair (V (save X)) u
    | none => ∅
  have hp (X : Raw) :
      accept (rawTest (tap f)) X = if f (save X) then 1 else 0 := by
    change Pr[= true | (pure (f (save X)) : ProbComp Bool)].toReal = _
    cases f (save X) <;> simp
  refine ⟨U,fun X hx ↦ ?_⟩
  have hh : f (save X) = true := by by_contra nf; simp [hp,nf] at hx
  obtain ⟨u,z,hc,hu⟩ := active_tag k A _ (ha _ hh) s c h
  have he (Y : Raw) : U Y = atPair (V (save Y)) u := by simp only [U,hc]
  constructor
  · rw [he]
    simpa [heavy] using hu
  intro Y hy hc' hr
  rw [he] at hr
  obtain ⟨hh',hv⟩ := hf c u z hc X Y hh hy hc' (fun l i hi ↦ hr l i (by simp [atPair,hi]))
  simp [he,hp,hh,hh',hv]

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
