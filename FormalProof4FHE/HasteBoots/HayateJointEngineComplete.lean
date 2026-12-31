module
public import FormalProof4FHE.HasteBoots.HayateJointEngineEntry

@[expose] public section
/-! An equivalent acceptance relation using the joint
vector check. Its pending value comes entirely from the run of
the child on the submitted deferred proof. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

variable (b : c.Process)

def openCheck :=
  Vectors.check c.api c.feed c.rest c.setup p.layout.lift p.layout.cap c.fit
    (c.piece b) c.pf

theorem check_iff (d : c.Dimensions) (resolve : c.Resolved) (t : Cursor) :
    c.openCheck b = .done t ↔
      c.run (c.adapt d b.beforeSeed b.supplied).claim = some (t.state,t) := by
  rw [openCheck,Vectors.check_iff,run_iff,Release.runs_iff,and_iff_left rfl]
  refine ⟨fun ⟨_,_,h⟩ => h,?_⟩
  intro h
  obtain ⟨_,ok⟩ := resolve
  exact ⟨c.adapt d b.beforeSeed b.supplied,ok,h⟩

theorem completed_iff (d : c.Dimensions) (resolve : c.Resolved)
    (t : Cursor) (s v : Transcript) :
    c.completed b d (.returned t s v) ↔
      c.openCheck b = .done t ∧ b.closed t.state = (s,v) := by
  rw [c.check_iff b d resolve]
  constructor
  · rintro ⟨digest,endp,run,eq⟩
    have same := ((Release.runs_iff _).mp ((c.run_iff ..).mp run)).2
    obtain ⟨rfl,h1,h2⟩ := Record.returned.inj eq
    subst digest
    exact ⟨run,Prod.ext h1 h2⟩
  rintro ⟨run,eq⟩
  exact ⟨_,_,run,by rw [returned,eq]⟩

def verifies (t : Cursor) :=
  c.guards ∧ c.matchesSum b.g b.h (c.played b) ∧ c.openCheck b = .done t

theorem deferred_iff (t : Cursor) (s v : Transcript) :
    c.accepts t s v ↔ ∃ a : c.Process, c.verifies a t ∧ a.closed t.state = (s,v) := by
  rw [c.accepts_iff]
  constructor
  · rintro ⟨ok,d,a,sum,complete⟩
    obtain ⟨verify,eq⟩ := (c.completed_iff a d ok.1.2 t s v).mp complete
    exact ⟨a,⟨ok,sum,verify⟩,eq⟩
  rintro ⟨a,⟨ok,sum,verify⟩,eq⟩
  have dir := ok.1.2
  obtain ⟨d,_⟩ := ok.1.2
  exact ⟨ok,d,a,sum,(c.completed_iff a d dir t s v).mpr ⟨verify,eq⟩⟩

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
