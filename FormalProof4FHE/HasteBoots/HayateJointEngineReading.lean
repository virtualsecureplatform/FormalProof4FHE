module
public import FormalProof4FHE.HasteBoots.HayateJointEngineSeal

@[expose] public section
/-! Contracts for canonical stage data, layout processing
and sparse weights. Match the actual library arguments, including
the sliced row buffer passed to the terminal. -/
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

def admissible := HayateDeferredStages.Valid c.input p.layout.lift

def beginOK :=
  0 < p.count ∧ 0 < c.u.claim.1.val.length ∧ c.role % 2 = 0 ∧
  (p.layout.lift = false → c.u.explicit = false ∧ c.admissible)

def stages : Stages p :=
  if h : c.admissible then HayateDeferredStages.stages c.input h else []

def lowAt (p : HayateReadRows.Plan r) :=
  if p.layout.lift then Deferred.low (logical p) 3 else logical p

def physical := evaluations (canonicalize c.pf.physical)

def physicalArgs : List Slot :=
  [c.job.stages.cell,c.layout.cell,c.job.physical.cell,.word 8,
    .word (Deferred.low (logical p) 3),.word 3,c.info.queries.cell,c.info.values.cell]

def fetch (args : List Slot) (log : Record) : Read :=
  checked args c.physicalArgs (some (passed c.admissible c.physical.cell,log))

def statement (args : List Slot) (log : Record) : Read :=
  match args with
  | [st,vs,.custom (.field g),.custom (.field h),.word 8] =>
    checked [st,vs] [c.job.stages.cell,c.info.values.cell] (some (summands c.stages g h,log))
  | [st,ls,vs,.word 8,.custom (.field g),.custom (.field h)] =>
    checked [st,ls,vs] [c.job.stages.cell,c.layout.cell,c.physical.cell]
      (some (summands c.stages g h,log))
  | _ => none

def compute (args : List Slot) (log : Record) : Read :=
  match args with
  | [geo,st,qs,.custom (.field g),z,k,d] =>
    let xs := (Source.collect scalar z).map value
    let ys := weights c.stages g xs
    checked [geo,st,qs,k,d]
      [c.job.geometry,c.job.stages.cell,c.info.queries.cell,.word (lowAt p),.word (dim p)]
      (some (Deferred.ok ys.cell,log))
  | _ => none

def read : ℕ → List Slot → Record → Read
  | 4,args,h => checked args [c.job.geometry] (some (shapeAt (dim p) empty,h))
  | 11,args,h => checked args
      [c.job.directory,c.job.context,c.job.roots.cell,c.info.counts.cell]
      (some (passed c.Resolved c.directory.cell,h))
  | 19,args,h => c.fetch args h
  | 20,args,h | 28,args,h => c.statement args h
  | 26,args,h => c.compute args h
  | 33,[sup,ws,.flag mode,opened,flat],h => some (elem (sparse sup ws mode opened flat),h)
  | 34,[.custom (.field x),.custom (.field y)],h => some (.flag (decide (x ≠ y)),h)
  | 39,args,h => c.authenticate args h
  | _,_,_ => none

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
