module
public import FormalProof4FHE.HasteBoots.HayateJointEngineLift

@[expose] public section
/-! Pass the directory, point and target buffer through
the Rust seed routine and into the joint claim in the extracted
verifier's register bank. -/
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

abbrev Process (c : Context p) := Path c.W c.u c.pf c.parent

variable (b : c.Process)

def played : Played := ⟨b.answers,b.beforeSeed,b.calls⟩

def piece (b : c.Process) := c.draft b.beforeSeed b.supplied

def verifyAt :=
  site 135 (arguments c.ready (c.here b.child) (items put b.supplied)
    (.digest (c.digest b.beforeSeed b.supplied))) (.seeded b.beforeSeed b.supplied)

def afterVerify (result : Slot) (log : Record) :=
  site 140 (afterOpening c.ready.parent (c.here b.child) result) log

theorem dir_owned : c.ready.a.directory =
    .data 0 (fun i => if i = 0 then (items bytes64 c.pf.directory.trees).cell
      else if i = 1 then (ints c.pf.directory.slots).cell
      else if i = 2 then (ints c.pf.directory.sizes).cell else .empty) := by
  change triple _ _ _ = _
  apply congrArg (Cell.data 0)
  funext i
  rcases i with _|(_|(_|_)) <;> rfl

theorem seed_step :
    c.machine.leads (c.seedAt (c.played b)) (c.verifyAt b) := by
  let z := items put b.supplied
  have flow := Deferred.seed c.service c.ready Record.initial (c.here b.beforeSeed) z c.dir_owned
  apply flow.pass (y := (bytes64 (c.digest b.beforeSeed b.supplied),c.here b.child,
    Record.seeded b.beforeSeed b.supplied))
  change checked [c.job.directory,c.job.targets.cell] [c.job.directory,c.job.targets.cell] _ = _
  rw [checked_eq]
  exact c.resume_eq c.after b.beforeSeed b.supplied

theorem verify_step (h : c.Dimensions) :
    sends c.machine (c.verifyAt b) (c.verified b.beforeSeed b.supplied h)
      (fun y => c.afterVerify b y.1 y.2) := by
  have flow := Deferred.verify c.service c.ready (Record.seeded b.beforeSeed b.supplied)
    (c.here b.child) (items put b.supplied) (.digest (c.digest b.beforeSeed b.supplied))
    (auth := fun i => if i = 0 then .custom (.auth c.pf.authentication) else .empty) rfl
  unfold reads at flow
  rw [← c.authenticate_eq b.beforeSeed b.supplied h]
  exact flow

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
