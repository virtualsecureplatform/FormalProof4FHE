module
public import FormalProof4FHE.HasteBoots.HayateJointEngineAuthentication

@[expose] public section
/-! Translate between helper argument vectors and the
typed scalar, field and transcript values. A missing return or a
mismatched argument cannot become an accepting execution. -/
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

inductive Record where
  | initial
  | seeded (pre : Transcript) (point : Vec Sextic)
  | verified (cursor : Cursor)
  | returned (cursor : Cursor) (parent child : Transcript)

abbrev Read := Option (Slot × Record)
abbrev Write := Option (Slot × Slot × Record)

def checked {A : Type} (got want : List Slot) (out : Option A) :=
  if got = want then out else none

theorem checked_eq {A : Type} (args : List Slot) (out : Option A) :
    checked args args out = out := ite_eq_left rfl

def scalar : Slot → Sextic
  | .custom (.scalar y) => y
  | _ => 0

def rawVec (xs : Slot) : Option (Vec Sextic) :=
  let l := Source.collect scalar xs
  if h : l.length < 2^64 then some ⟨l,h⟩ else none

theorem collect_eq (l : List Sextic) :
    Source.collect scalar (ofList put l).cell = l := by
  rw [Source.collect_ofList]
  exact List.map_id _

theorem rawVec_eq (l : Vec Sextic) : rawVec (items put l).cell = some l := by
  simp only [rawVec,items,collect_eq,dite_eq_left l.property]

def passed (test : Prop) (x : Slot) := if test then Deferred.ok x else Deferred.error

def fieldOf (z : State) := value (reply z.values)

def pointOf (l : List Sextic) := ofList put l

def summands (ss : Stages p) (g h : K) : Slot :=
  .pair (support ss h).cell (elem (initial ss g h))

def iterate (W : World) (s : Transcript) (ps : List (Sextic × Sextic)) (sum : K)
    (owner : Transcript) (log : Record) : Write :=
  (play W 0 s ps).map fun a =>
    (.pair (pointOf a.point).cell (elem (fold sum ps (a.point.map value))),
      .custom (.child owner a.next),log)

def sampleAt (W : World) (s : Transcript) (l : String) (owner : Transcript) (log : Record) : Write :=
  (sample W s l).map fun z => (elem (fieldOf z),.custom (.child owner (resumeAt W z)),log)

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
