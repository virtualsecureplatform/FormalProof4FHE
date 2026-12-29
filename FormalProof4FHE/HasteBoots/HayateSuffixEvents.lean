module
public import FormalProof4FHE.HasteBoots.HayateSuffixCapture

@[expose] public section
/-!
# Finite successful reads and events of the proof-only recorder

The recording step adds no read in the setup phase. Later, it
needs at most the same fixed prefix as the full recorder.
-/
namespace FormalProof4FHE.HasteBoots.HayateSuffixEvents

open InputIndexedOracle (World shake)
open HayateWire (contents)
open HayateFinitePath (Reads Local Finite)
open HayateXofReader (Verifier run)
open HayateArchive (State save page book boot capture)
open HayateSuffixCapture (record result state trim erase)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateFullEvents (event)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

variable {m : ℕ} {S Z : Type} (v : Verifier m S) (cut : ℕ)
    (w : World) (s : S) (j : ℕ)

theorem quiet (before : j < cut) (h : Local v w j (run v w s j)) :
    Local (record v cut) w j (result v cut w s j) := by
  intro x e
  change v.ask j (result v cut w s j).1 = some x at e
  rw [state] at e
  obtain ⟨k,hk⟩ := h x e
  refine ⟨k,fun a ha => ?_⟩
  simp only [record,ite_eq_left before,state,hk a ha]

theorem online (h : Local v w j (run v w s j)) :
    Local (record v cut) w j (result v cut w s j) := by
  by_cases before : j < cut
  · exact quiet v cut w s j before h
  intro x e
  change v.ask j (result v cut w s j).1 = some x at e
  rw [state] at e
  obtain ⟨k,hk⟩ := h x e
  refine ⟨max k (576*8),?_⟩
  intro a ha
  have eq : page a = page (shake w (contents x)) :=
    funext fun t => ha t.val (lt_of_lt_of_le t.isLt (le_max_right _ _))
  simp only [record,ite_eq_right before,state,e,save,eq,
    hk a (fun i lt => ha i (lt_of_lt_of_le lt (le_max_left _ _)))]

theorem finite (h : Finite v w s j) : Finite (record v cut) w (s,[]) j :=
  fun i hi => online v cut w s i (h i hi)

theorem reads (init : Z → S) (verify : S → Prop) (h : Reads v j init verify) :
    Reads (record v cut) j (boot init) (fun z => verify z.1) := by
  intro world input ok
  apply finite
  apply h
  rw [← state v cut]
  exact ok

variable {l : ℕ} {B : Type} [Fintype B] [DecidableEq B] (p : Circuit m l B) (q : ℕ)
    (init : Work (D m) (X m) B → S) (a e : State m S → Prop)

theorem equal (all : ∀ world input, (book v world (init input) cut).length = cut) :
    event (record v cut) (cut+j) p q (boot init) a e =
      event (capture v) (cut+j) p q (boot init) (a ∘ trim cut) (e ∘ trim cut) := by
  unfold event HayateFull.probability
  have eq : HayateFull.loss (record v cut) (cut+j) (boot init) a id e =
      HayateFull.loss (capture v) (cut+j) (boot init) (a ∘ trim cut) id (e ∘ trim cut) := by
    funext world input
    have same := erase v cut world _ j (all world input)
    unfold result HayateArchive.result at same
    simp only [HayateFull.loss,boot,id_eq,Function.comp_apply,same]
  rw [eq]

end
end FormalProof4FHE.HasteBoots.HayateSuffixEvents
