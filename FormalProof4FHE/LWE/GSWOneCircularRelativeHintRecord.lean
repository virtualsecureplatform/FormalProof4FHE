import FormalProof4FHE.LWE.GSWOneCircularHintRecordsSecurity
import FormalProof4FHE.LWE.GSWOneCircularHintCompletionsSecurity

/-! # An explicit completion code for the relative hint record -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HintCompletions (Codes Records Separates Recovers)
open HintRecords (summary pins)

/-! ## A common record and an explicit code -/

section
variable (k : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "L" => PrecisionBudget.span k
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k))

noncomputable def code (a : Rows) (c : Col) : Rows → Fin (2^u) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Bits u) = 2^u by simp [Bits])) ∘ pins k e a c

theorem separates (a : Rows) (c : Col) :
    Separates k c (summary k e a c) (code k e a c) := by
  intro h y hs hp
  have he := (Fintype.equivFinOfCardEq (show Fintype.card (Bits u) = 2^u by
    simp [Bits])).injective hp
  have hh := HintRecords.recover k e a c _ _ hs he
  simpa only [HintCompletions.erasing] using hh

theorem constant {a : Rows} {c : Col} {D : Joint}
    (h : HintCompletions.Reads k c (summary k e a c) D) :
    HintRecords.Record k e a c D 1 := by
  refine ⟨fun _ ↦ 0,fun x y he _ ↦ ?_⟩
  have ht := h x y (by simpa only [HintRecords.erased] using he)
  unfold HintSlices.reaction
  rw [ht]

end

section

def Model (u j : ℕ → ℕ) (Y : Records) :=
  ∀ᶠ i in atTop, ∃ (hi : j i < (aux i).choose 2) (v : ℕ)
      (e : Fin (u i) ⊕ Fin v ≃ Fin (aux i)) (a : Bits ((aux i).choose 2)),
    Y i = summary i e a ⟨j i,hi⟩

noncomputable def standard (u j : ℕ → ℕ) (a : ∀ i, Bits ((aux i).choose 2)) : Records :=
  fun i ↦ if h : u i ≤ aux i ∧ j i < (aux i).choose 2
    then summary i (BlockLWE.coords h.1) (a i) ⟨j i,h.2⟩ else id

theorem placement {u j : ℕ → ℕ} (hu : ∀ᶠ i in atTop, u i ≤ aux i)
    (hj : HiddenHint.Available j) (a : ∀ i, Bits ((aux i).choose 2)) :
    Model u j (standard u j a) := by
  filter_upwards [hu,hj] with i hi hx
  exact ⟨hx,_,BlockLWE.coords hi,a i,by simp [standard,hi,hx]⟩

theorem recovery {u j : ℕ → ℕ} {Y : Records} (h : Model u j Y) :
    ∃ L : Codes (fun i ↦ 2^u i), Recovers j Y L := by
  let ok (i : ℕ) (l : Bits ((aux i).choose 2) → Fin (2^u i)) :=
    ∃ hi : j i < (aux i).choose 2, Separates i ⟨j i,hi⟩ (Y i) l
  let L : Codes (fun i ↦ 2^u i) := fun i ↦
    if ht : ∃ l, ok i l then ht.choose else fun _ ↦ ⟨0,by positivity⟩
  refine ⟨L,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hx,v,e,a,he⟩ := hi
  have ht : ∃ l, ok i l := ⟨code i e a ⟨j i,hx⟩,hx,he ▸ separates i e a ⟨j i,hx⟩⟩
  change ok i (L i)
  unfold L
  rw [dite_eq_left ht]
  exact ht.choose_spec

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeHint
