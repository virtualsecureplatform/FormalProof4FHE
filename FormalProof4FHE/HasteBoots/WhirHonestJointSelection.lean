module
public import FormalProof4FHE.HasteBoots.WhirHonestJointPublic
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSplitProgram
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSplitReplay
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSplitBias

@[expose] public section
/-! Allow scalar reads in preparation. Account only for scalar bytes reused by the selected audit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointSelection
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamProfile (Profile profile)
open WhirHonestStreamSplitRequest (check forged falseClaim same stable)
open WhirLifetimeSearch (path)
open WhirLogSelection (Trace)
open WhirHonestStreamSplitMass (mix overlap)
open WhirHonestStreamSplitProgram (freeze retained replay)
open WhirHonestStreamSplitLaw (budget)
open WhirHonestScalarScope (Clear)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (r : Profile)

def within (l : Trace) := (l.filter (retained (Clear r.d))).length ≤ 2^46

def bad (x : X) : Set World := {w | profile (route x).table.design.c = r ∧ w ∈ falseClaim (route x)}

private theorem determined (x : X) (w v : World)
    (eq : path ((check ∘ route) x) w = path ((check ∘ route) x) v) :
    w ∈ bad route r x → v ∈ bad route r x :=
  fun h => ⟨h.1,stable _ w v eq h.2⟩

theorem independent : budget (Clear r.d) p (within r) (bad route r) ≤ 7 / 2^83 := by
  apply WhirHonestStreamSplitLaw.average
  intro ref
  let q := freeze (Clear r.d) ref p
  refine (measure_mono ?_).trans (WhirHonestJointPublic.sound q route r)
  rintro w ⟨small,eq,hit⟩
  have e := congrArg Prod.fst (replay (Clear r.d) ref p w)
  change value q w = value p (mix (Clear r.d) ref w) at e
  refine ⟨?_,?_,WhirHonestJointReplay.fresh r.d ref p w,?_⟩
  · unfold q cost
    rw [replay]
    exact small
  · rw [e]
    exact eq
  · rw [same]
    exact ⟨trivial,by rw [e]; exact hit⟩

def sharedBytes (w : World) := overlap (Clear r.d) (path p w)
  (path (check (route (value p w))) w)

theorem sound :
    law {w | within r (path p w) ∧ profile (route (value p w)).table.design.c = r ∧
      sharedBytes p route r w = 0 ∧ w ∈ forged p route} ≤ 7 / 2^83 := by
  have h := (WhirHonestStreamSplitReplay.transfer (Clear r.d) p (within r) (check ∘ route)
    (bad route r) (determined route r) 0).trans (mul_le_mul' le_rfl (independent p route r))
  rw [pow_zero,one_mul] at h
  refine (measure_mono ?_).trans h
  rintro w ⟨ok,eq,zero,hit⟩
  rw [same] at hit
  exact ⟨ok,⟨eq,hit.2⟩,zero.le⟩

theorem residual :
    law {w | within r (path p w) ∧ profile (route (value p w)).table.design.c = r ∧
      w ∈ forged p route} ≤ 7 / 2^83 +
      WhirHonestStreamSplitBias.extra (Clear r.d) p (within r) (check ∘ route) (bad route r) := by
  refine (measure_mono ?_).trans ((WhirHonestStreamSplitBias.bound (Clear r.d) p (within r)
    (check ∘ route) (bad route r) (determined route r)).trans
      (add_le_add (independent p route r) le_rfl))
  rintro w ⟨ok,eq,hit⟩
  rw [same] at hit
  exact ⟨ok,eq,hit.2⟩

theorem soundWithReuse
    (gain : WhirHonestStreamSplitBias.extra (Clear r.d) p (within r) (check ∘ route)
      (bad route r) ≤ 1 / 2^83) :
    law {w | within r (path p w) ∧ profile (route (value p w)).table.design.c = r ∧
      w ∈ forged p route} ≤ 1 / 2^80 := by
  refine (residual p route r).trans ((add_le_add le_rfl gain).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestJointSelection
