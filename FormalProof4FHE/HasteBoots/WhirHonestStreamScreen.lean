module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Read the shared-byte count on the executed logs without making any new queries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamScreen
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (loss bad)
open WhirHonestStreamExposure (weighted average)
open WhirHonestStreamRouting (program)
open WhirHonestAdaptivePlan (value result)
open WhirFixedAssignment (Fixed)
open WhirLogSelection (overlap partition)
open WhirLookupRegistration (monitor monitored)
open WhirLifetimeSearch (path)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (k : ℕ)

def sharedBytes (w : World) :=
  overlap (path p w) (path (audit (route (value p w))) w)

theorem bounded :
    law {w | w ∈ loss (program p route) ∧ sharedBytes p route w ≤ k} ≤ 256^k * (1 / 2^78) := by
  let menu := fun x => ({route x} : Finset Request)
  have one : average p menu = 1 := by
    unfold WhirHonestStreamExposure.average
    simp only [menu,Finset.card_singleton,Nat.cast_one,mul_one]
    rw [← WhirLogSelection.partition,measure_univ]
  have h := weighted k p menu
  rw [one,one_mul] at h
  refine (measure_mono ?_).trans h
  rintro w ⟨⟨f,hit,fail⟩,small⟩
  rw [program,result] at hit
  exact ⟨route (value p w),Finset.mem_singleton_self _,⟨f,hit,fail⟩,small⟩

theorem fresh (separate : ∀ w, sharedBytes p route w = 0) :
    law (loss (program p route)) ≤ 1 / 2^78 := by
  simpa only [separate,le_refl,and_true,Set.ofPred_mem_eq,pow_zero,one_mul] using bounded p route 0

def excess : Set World := {w | value (program p route) w ≠ none ∧ k < sharedBytes p route w}

theorem original :
    law (loss (program p route)) ≤ 256^k * (1 / 2^78) + law (excess p route k) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (bounded p route k) le_rfl))
  intro w h
  rcases le_or_gt (sharedBytes p route w) k with le|gt
  · exact Or.inl ⟨h,le⟩
  · obtain ⟨f,eq,_⟩ := h
    exact Or.inr ⟨Option.ne_none_iff_exists'.mpr ⟨f,eq⟩,gt⟩

def screen : Program (Option Fixed) :=
  OracleProgram.bind (monitor p (fun l x => (l,x))) fun pair =>
    monitor (audit (route pair.2)) fun t y => if overlap pair.1 t ≤ k then y else none

theorem sameLog (w : World) : path (screen p route k) w = path (program p route) w := by
  unfold path screen program
  rw [OracleProgram.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind,
    ObservationReplay.run_bind]
  simp only [monitored]

theorem decision (w : World) : value (screen p route k) w =
    if sharedBytes p route w ≤ k then value (program p route) w else none := by
  rw [screen,result,program,result]
  unfold sharedBytes value path
  simp only [monitored]

theorem checked : law (loss (screen p route k)) ≤ 256^k * (1 / 2^78) := by
  refine (measure_mono ?_).trans (bounded p route k)
  rintro w ⟨f,hit,fail⟩
  rw [decision] at hit
  split at hit
  · exact ⟨⟨f,hit,fail⟩,by assumption⟩
  · cases hit

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamScreen
