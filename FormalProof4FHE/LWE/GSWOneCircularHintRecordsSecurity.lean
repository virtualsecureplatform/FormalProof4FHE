import FormalProof4FHE.LWE.GSWOneCircularHintRecordsGroup

/-! # Genuine prediction with relative hints and additional labels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintRecords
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
open FreeSet (aux index)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint)

open SingleHint (Fits Tests)
open HiddenHint (erase success)

open HintSlices (Cover reaction)

/-! ## Prediction from relative hints and a further arbitrary short label -/

section

/-! ## Dependence on the erased hint through a short list or its real span -/

section
variable (k : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k))

def Spanned (a : Rows) (c : Col) (D : Joint) (r : ℕ) :=
  ∀ z : Rows, ∃ f : Fin r → Table k → ℝ, ∀ h : Rows,
    summary k e a c h = summary k e a c z →
      reaction k c D h ∈ Submodule.span ℝ (Set.range f)

def Record (a : Rows) (c : Col) (D : Joint) (r : ℕ) :=
  ∃ L : Rows → Fin r, ∀ h y : Rows,
    summary k e a c h = summary k e a c y →
    L (erase k c h) = L (erase k c y) →
    reaction k c D h = reaction k c D y

theorem span {a : Rows} {c : Col} {D : Joint} {r : ℕ} (hr : Record k e a c D r) :
    Spanned k e a c D r := by
  obtain ⟨L,hl⟩ := hr
  intro z
  let validLabel (i : Fin r) (h : Rows) :=
    summary k e a c h = summary k e a c z ∧ L (erase k c h) = i
  let pick (i : Fin r) := if h : ∃ y, validLabel i y then h.choose else z
  refine ⟨reaction k c D ∘ pick,fun h hh ↦ Submodule.subset_span ⟨L (erase k c h),?_⟩⟩
  have hy : validLabel (L (erase k c h)) (pick (L (erase k c h))) := by
    have he : ∃ y, validLabel (L (erase k c h)) y := ⟨h,hh,rfl⟩
    unfold pick
    rw [dite_eq_left he]
    exact he.choose_spec
  exact hl _ _ (hy.1.trans hh.symm) hy.2

theorem all (a : Rows) (c : Col) (D : Joint) : Record k e a c D (2^u) := by
  let p : Bits u ≃ Fin (2^u) := Fintype.equivFinOfCardEq (by simp [Bits])
  refine ⟨p ∘ pins k e a c,fun h y hs hp ↦ ?_⟩
  have hx (z : Rows) : pins k e a c (erase k c z) = pins k e a c z := by
    funext i
    simp [pins,HiddenHint.erase]
  have hh := p.injective hp
  rw [hx,hx] at hh
  unfold HintSlices.reaction
  rw [recover k e a c h y hs hh]

theorem covered {a : Rows} {c : Col} {D : Joint} {r : ℕ} (hr : Spanned k e a c D r) :
    Cover k u c D (1+(r:ℝ)) := by
  apply HintSlices.spanned k c D (familyAt k e a) (valid k e a) (uniform k e a)
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ add_le_add le_rfl ?_
  obtain ⟨f,hf⟩ := hr z
  apply Nat.cast_le.mpr
  exact (HintRank.expanded _ f (fun x ↦ hf _ (invariant k e a c z x))).trans_eq (Fintype.card_fin _)

end

end

/-! ## Missing-hint prediction with relative bits and arbitrary additional short labels -/

section

/-! ## Genuine prediction using the entire table, the record and a polynomial list -/

section
local notation "Frame" i:arg u:arg v:arg => Fin u ⊕ Fin v ≃ Fin (aux i)

theorem secure {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i (u i) v) a c D, Fits i D (P.eval i) →
        Spanned i e a c D (Q.eval i) → |success i c D - 1/2| ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := HintSlices.secure u hl P (1+Q)
  refine ⟨δ,hn,fun i _ e a c D hd hr ↦ hc i c D hd ?_⟩
  rw [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  exact covered i e hr

theorem records {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i (u i) v) a c D, Fits i D (P.eval i) →
        Record i e a c D (Q.eval i) → |success i c D - 1/2| ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := secure hl P Q
  exact ⟨δ,hn,fun i v e a c D hd hr ↦ hc i v e a c D hd (span i e hr)⟩

def Reads (u j : ℕ → ℕ) (D : Tests) :=
  ∃ Q : Polynomial ℕ, ∀ᶠ i in atTop, ∀ h : j i < (aux i).choose 2,
    ∃ (v : ℕ) (e : Frame i (u i) v) (a : Bits ((aux i).choose 2)),
      Spanned i e a ⟨j i,h⟩ (D i) (Q.eval i)

theorem covers {u j : ℕ → ℕ} {D : Tests} (h : Reads u j D) :
    HintSlices.Covered u j D := by
  obtain ⟨Q,hq⟩ := h
  refine ⟨1+Q,?_⟩
  filter_upwards [hq] with i hi
  intro hh
  obtain ⟨v,e,a,ht⟩ := hi hh
  rw [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  exact covered i e ht

theorem stored {u j : ℕ → ℕ} (hl : OuterLWE.Secure index u)
    (hu : ∀ᶠ i in atTop, u i ≤ aux i) (hj : HiddenHint.Available j)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hc : ∀ r, Reads u j (fun i ↦ HiddenHint.predict i (j i) r (F i))) :
    DigitSlice.Secure noise F :=
  HintSlices.stored hl hu hj P F hf fun r ↦ covers (hc r)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintRecords
