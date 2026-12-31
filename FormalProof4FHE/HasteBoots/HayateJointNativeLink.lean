module
public import FormalProof4FHE.HasteBoots.HayateJointNativeRegistration

@[expose] public section
/-! The calls at the seed and finish boundaries share
the same byte oracle as the field draws and projected hashing.
Only the matching owner and profile can finish the child. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open HayateSwitch.Source
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8 appendBytes challengeBytes requestInput finishLinkedChild)
namespace Link

variable (W : World) (parent child : Transcript) (result : Digest)


abbrev resultLabel := "hayate/prs/batchfold/result/v1"

def prior (data : Seed.Payload) :=
  appendBytes child (utf8 Seed.claimsLabel) (Seed.payload.encode data)

def input (data : Seed.Payload) := requestInput (prior child data) (utf8 Seed.seedLabel) 64

def seeded (data : Seed.Payload) :=
  (challengeBytes W (prior child data) (utf8 Seed.seedLabel) 64).run.1.2

def posted := appendBytes child (utf8 resultLabel) (List.ofFn result)

def finishInput :=
  requestInput (posted child result) (utf8 "classical child finish") 64

def linked := (finishLinkedChild W parent (posted child result) (utf8 label)).run.1

inductive Token where
  | parent (value : Transcript)
  | child (owner value : Transcript)
  | directory (v : Vectors.Descriptors)
  | vector (v : Vec Sextic)
  | digest (value : Digest)

abbrev Slot := Cell Token

inductive Event where
  | none
  | seeded (input : Bytes) (child : Transcript)
  | linked (input : Bytes) (parent child : Transcript)

def byte : Slot → Fin 256
  | .word n => Fin.ofNat _ n
  | _ => 0

def body (args : Slot) : Option Seed.Payload :=
  match args.field 0,args.field 1,args.field 2 with
  | .custom (.directory dir),.custom (.vector point),.custom (.vector targets) =>
    some (dir.trees,dir.slots,dir.sizes,point,targets)
  | _,_,_ => none

def seedCall : Calls Token Event := fun id args m =>
  match id,args with
  | 148,[.ptr k,l,x] => do
    let .custom (.child owner s) := m.slots k | none
    let data ← body x
    let t := appendBytes s (Source.collect byte l) (Seed.payload.encode data)
    return (.empty,m.write k (.custom (.child owner t)))
  | 149,[.ptr k,l,.ptr j] => do
    let .custom (.child owner s) := m.slots k | none
    let .vector n _ := m.slots j | none
    guard (n = 64)
    let title := Source.collect byte l
    let key := requestInput s title n
    let t := (challengeBytes W s title n).run.1.2
    let out := Single.Xof.hash W key
    let mem := (m.write j (.custom (.digest out))).write k (.custom (.child owner t))
    return (.empty,{mem with state := .seeded key t})
  | _,_ => none

def seedVM : Machine Token Event := ⟨fun _ => .empty,seedCall W⟩

def startSeed (dir : Vectors.Descriptors) (point targets : Vec Sextic) : Progress Token Event :=
  .atBlock 0 ⟨fun
    | 1 => .ptr 30
    | 2 => .custom (.directory dir)
    | 3 => .custom (.vector point)
    | 4 => .custom (.vector targets)
    | 30 => .custom (.child parent child)
    | _ => .empty, .none⟩

def runSeed (dir : Vectors.Descriptors) (point targets : Vec Sextic) :=
  (seedVM W).run Library.seed (startSeed parent child dir point targets) 3

theorem seed_eq (dir : Vectors.Descriptors) (point targets : Vec Sextic) :
    let data : Seed.Payload := (dir.trees,dir.slots,dir.sizes,point,targets)
    runSeed W parent child dir point targets = .returned
      (.custom (.digest (Single.Xof.hash W (input child data))))
      (.seeded (input child data) (seeded W child data)) := by
  rfl

end Link

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
