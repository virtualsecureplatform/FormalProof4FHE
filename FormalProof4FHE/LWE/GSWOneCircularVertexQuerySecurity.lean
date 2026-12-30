import FormalProof4FHE.LWE.GSWOneCircularVertexQueryLaw

/-! # The two bounds for vertex hint queries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexQuery
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open TriangleWeak (Weak)
open VertexPad (Tests Admissible)

/-! ## An ordinary LWE estimate for guessing a balanced vertex predicate -/

section

variable {l : ℕ → ℕ}
local notation "Frame" i:arg u:arg v:arg => Fin u ⊕ Fin v ≃ Fin (aux i)

abbrev BitsAt := ∀ i, Bits (aux i) → Bool
abbrev Menus (m : ℕ → ℕ) := ∀ i, Bits (aux i) → Fin (m i) → Bits ((aux i).choose 2)

variable (b : BitsAt) (A : Menus l)

def Sees (D : Tests) := ∀ᶠ i in atTop, only i (A i) (D i)

def Groups (u : ℕ → ℕ) :=
  ∀ᶠ i in atTop, Balanced i (b i) (A i) ∧
    ∃ (v : ℕ) (e : Frame i (u i) v) (p : Fin v → Option (Fin (u i))), Depends i e p (A i)

def Fallible (D : Tests) := Weak (fun i ↦ success i (b i) (D i))

def Private := ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D → Sees A D → Fallible b D

theorem near {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (hg : Groups b A u)
    (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) (hs : Sees A D) :
    negligible (fun i ↦ ENNReal.ofReal |success i (b i) (D i) - 1/2|) := by
  obtain ⟨δ,hn,hb⟩ := VertexGroups.records hl (P+1) 2
  refine negligible_of_eventuallyLE ?_ hn
  filter_upwards [hg,hs] with i hi h
  obtain ⟨hbal,v,e,p,he⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  rw [success,← uniform i hbal h]
  refine (VertexGroups.compare i _).trans (hb i v e p _ ?_ ?_)
  · rw [Polynomial.eval_add,Polynomial.eval_one]
    exact circuit i (b i) (hd i)
  rw [Polynomial.eval_ofNat]
  exact records i e p (b i) h he

theorem private_of_groups {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (hg : Groups b A u) :
    Private b A := by
  intro P D hd hs
  have hh : Weak (fun _ ↦ 1/2) := by
    refine ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop 2] with i hi
    rw [pow_one]
    linarith [show (2:ℝ) ≤ i by exact_mod_cast hi]
  exact SampleTest.transport hh (near b A hl hg P D hd hs)
    (Eventually.of_forall fun _ ↦ le_abs_self _)

end

/-! ## Weak prediction of a vertex predicate implies the original stored comparison -/

section

variable {l : ℕ → ℕ}
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

variable (b : BitsAt) (A : Menus l)

def Exact := ∀ᶠ i in atTop, Lists i (b i) (A i)

def queries : HintLists.Queries l := fun i ↦ query i (A i)

noncomputable def predict (r : ℕ) (F : Observers) : Tests :=
  fun i ↦ HintLists.answer i r (F i) ∘ A i

def Compiled (F : Observers) := ∀ r, Fallible b (predict A r F)

theorem sees (r : ℕ) (F : Observers) : Sees A (predict A r F) :=
  Eventually.of_forall fun i _ _ h ↦ congrArg (HintLists.answer i r (F i)) h

theorem efficient (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (r : ℕ) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    Admissible (HintAgreement.price r P Q) (predict A r F) :=
  fun i h ↦ HintLists.size_bound i r P Q _ (hf i) (A i h) (hq i)

theorem equivalent (he : Exact b A) (F : Observers) :
    Compiled b A F ↔ HintLists.Compiled (queries A) F := by
  refine forall_congr' fun r ↦ MissingDigit.congr ?_
  filter_upwards [he] with i hi
  exact identity i hi (HintLists.answer i r (F i))

theorem compiled (hl : regular) (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (he : Exact b A) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled b A F :=
  (HintLists.compiled (queries A) hl Q hq P F hf).trans (equivalent b A he F).symm

theorem full_iff (hl : regular) (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (he : Exact b A) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled b A F :=
  ⟨fun h P F hf ↦ (compiled b A hl Q hq he P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled b A hl Q hq he P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (he : Exact b A) (hp : Private b A) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff b A hl Q hq he).mpr fun P F hf r ↦ ?_⟩
  exact hp (HintAgreement.price r P Q) _ (efficient A Q hq r P F hf) (sees A r F)

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexQuery
