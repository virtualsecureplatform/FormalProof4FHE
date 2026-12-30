import FormalProof4FHE.LWE.GSWOneCircularHintCompletionsCompare

/-! # Weak bit prediction under polynomial ambiguity of the visible hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintCompletions
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open ColumnSum (reader)

open PairSyndrome (hint)

open SingleHint (Tests Admissible)

/-! ## From polynomial lists to predicting one erased hint with compressed side information -/

section

abbrev Records := ∀ i, Bits ((aux i).choose 2) → Bits ((aux i).choose 2)
abbrev Codes (l : ℕ → ℕ) := ∀ i, Bits ((aux i).choose 2) → Fin (l i)

def FitsRecord (j : ℕ → ℕ) (R' : Records) (D : Tests) :=
  ∀ᶠ i in atTop, ∀ h : j i < (aux i).choose 2, Reads i ⟨j i,h⟩ (R' i) (D i)

def Private (j : ℕ → ℕ) (R' : Records) :=
  ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D →
    FitsRecord j R' D → HiddenHint.Fallible j D

variable {l : ℕ → ℕ} (j : ℕ → ℕ) (R' : Records) (L : Codes l)

def Recovers :=
  ∀ᶠ i in atTop, ∃ h : j i < (aux i).choose 2, Separates i ⟨j i,h⟩ (R' i) (L i)

noncomputable def queries : HintLists.Queries l :=
  fun i ↦ query i (j i) (R' i) (L i)

noncomputable def predict (r : ℕ) (F : Observers) : Tests :=
  fun i ↦ reader i (j i) (R' i) (L i) (HintLists.answer i r (F i))

def Compiled (F : Observers) :=
  ∀ r : ℕ, HiddenHint.Fallible j (predict j R' L r F)

theorem depends (r : ℕ) (F : Observers) : FitsRecord j R' (predict j R' L r F) :=
  Eventually.of_forall fun i h ↦ seen i h _ _ _

theorem efficient (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (r : ℕ) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    Admissible (HintAgreement.price r P Q) (predict j R' L r F) :=
  fun i ↦ build i (j i) (R' i) (L i) _ (fun A ↦ HintLists.size_bound i r P Q _ (hf i) A (hq i))

theorem exact (he : Recovers j R' L) (F : Observers) :
    Compiled j R' L F ↔ HintLists.Compiled (queries j R' L) F := by
  refine forall_congr' fun r ↦ MissingDigit.congr ?_
  filter_upwards [he] with i hi
  obtain ⟨h,ht⟩ := hi
  exact identity i h ht (HintLists.answer i r (F i))
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (he : Recovers j R' L) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled j R' L F :=
  (HintLists.compiled (queries j R' L) hl Q hq P F hf).trans (exact j R' L he F).symm

theorem full_iff (hl : regular) (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (he : Recovers j R' L) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled j R' L F :=
  ⟨fun h P F hf ↦ (compiled j R' L hl Q hq he P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled j R' L hl Q hq he P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (he : Recovers j R' L) (ha : Private j R') :
    Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff j R' L hl Q hq he).mpr fun P F hf r ↦ ?_⟩
  exact ha _ _ (efficient j R' L Q hq r P F hf) (depends j R' L r F)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintCompletions
