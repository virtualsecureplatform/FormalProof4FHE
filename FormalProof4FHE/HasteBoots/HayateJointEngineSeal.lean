module
public import FormalProof4FHE.HasteBoots.HayateJointEngineValues

@[expose] public section
/-! Marshal the claim between the two extracted methods.
The digest and pending point are available to authentication only
after the seed body returns normally. -/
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

def enterSeed (owner s : Transcript) (z : Vec Sextic) : Write :=
  match Link.runSeed c.W owner s c.pf.directory z c.pf.targets with
  | .returned (.custom (.digest d)) (.seeded _ child) =>
    some (bytes64 d,.custom (.child owner child),.seeded s z)
  | _ => none

def resume (owner s : Transcript) (x : Slot) : Write :=
  (rawVec x).bind (c.enterSeed owner s)

def digest (s : Transcript) (z : Vec Sextic) :=
  c.api.hash (Link.input s (Vectors.payload (c.draft s z) c.pf))

def child (s : Transcript) (z : Vec Sextic) :=
  Link.seeded c.W s (Vectors.payload (c.draft s z) c.pf)

theorem resume_eq (owner s : Transcript) (z : Vec Sextic) :
    c.resume owner s (items put z).cell = some
      (bytes64 (c.digest s z),.custom (.child owner (c.child s z)),.seeded s z) := by
  rw [resume,rawVec_eq]
  rfl

def argument (s : Transcript) (z : Vec Sextic) :=
  Deferred.claim c.ready (.digest (c.digest s z)) (items put z)

def verified (s : Transcript) (z : Vec Sextic) (h : c.Dimensions) : Read :=
  match c.run (c.adapt h s z).claim with
  | some (d,t) => some (.present (bytes64 d),.verified t)
  | none => some (.absent,.seeded s z)

def authenticate (args : List Slot) : Record → Read
  | .seeded s z => checked args [.custom c.job.code,c.argument s z,c.job.auth]
      (if h : c.Dimensions then c.verified s z h else none)
  | _ => none

theorem authenticate_eq (s : Transcript) (z : Vec Sextic) (h : c.Dimensions) :
    c.authenticate [.custom c.job.code,c.argument s z,c.job.auth] (.seeded s z) =
      c.verified s z h := by
  rw [authenticate,checked_eq,dite_eq_left h]

def close (owner s o : Transcript) (d : Digest) (t : Cursor) : Write :=
  match Link.runFinish c.W owner s d o with
  | .returned (.data 0 _) (.linked _ finalParent child) =>
    some (.absent,.custom (.parent finalParent),.returned t finalParent child)
  | .returned (.data 1 _) _ => some (Deferred.error,.custom (.parent owner),.verified t)
  | _ => none

theorem close_eq (owner s : Transcript) (d : Digest) (t : Cursor)
    (linked : owner.profile = s.profile) :
    c.close owner s owner d t =
      let next := Link.linked c.W owner s d
      some (.absent,.custom (.parent next.1),.returned t next.1 next.2) := by
  rw [close,Link.finish_eq,ite_eq_left ⟨rfl,linked⟩]
  rfl

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
