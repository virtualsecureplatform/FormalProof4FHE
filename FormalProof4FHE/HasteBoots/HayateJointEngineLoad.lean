module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInput

@[expose] public section
/-! Load the proof and geometry into the extracted slot
layout. Directory structure and the cap are fixed before the two
batching challenges, independently of the authentication point. -/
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

def job : Job Item where
  logical := logical p
  width := 8
  inner := inner p
  geo := empty
  code := .code c.setup p.layout.lift
  context := bytes64 c.u.ctx
  role := c.role
  roots := ofList bytes64 (List.ofFn p.layout.commit)
  stages := ofList id (List.ofFn c.stageAt)
  supplied := c.suggested
  directory := dir c.pf.directory
  physical := evaluations c.pf.physical
  rounds := items coeff c.pf.rounds
  targets := items put c.pf.targets
  auth := packed c.pf.authentication

def counts (p : HayateReadRows.Plan r) : ArrayView :=
  ofList Cell.word (List.ofFn p.layout.rows)

def info : Info Item where
  queries := items (fun xs => (questions xs).cell) c.u.claim.2.1
  values := evaluations c.u.claim.2.2
  layouts := c.layouts
  explicit := c.u.explicit
  counts := counts p

def parentAt : Slot := .custom (.parent c.parent)
def after : Transcript := (beginAt c.W c.u c.parent).1
def here (s : Transcript) : Slot := .custom (.child c.after s)

def start := c.here (beginAt c.W c.u c.parent).2

def init : Initial Item := ⟨c.job,c.info,.custom (.parent c.after)⟩

def draft (s : Transcript) (z : Vec Sextic) : Vectors.Pending p.count c.width :=
  ⟨c.u.ctx,p.layout.commit,p.layout.rows,p.size.trans c.size,z,HayateHistory.frames s.input⟩

def original := c.draft c.parent ⟨[],by decide⟩

def Dimensions := Vectors.Dimensions c.original c.pf p.layout.cap

def Resolved :=
  ∃ h : c.Dimensions, Directory.resolve (Vectors.tables c.original c.pf)
    h.valid c.fit (Single.Xof.hash c.W)

def group (l : Joint.Layout n) (g : Fin l.groups) : Slot :=
  .pair (bytes64 (l.root g)) (.vector (l.width g) (fun i =>
    if h : i < l.width g then .word (l.index ⟨g,⟨i,h⟩⟩).val else .empty))

def groups (l : Joint.Layout n) : ArrayView :=
  ⟨l.groups,fun i => if h : i < l.groups then group l ⟨i,h⟩ else .empty⟩

def directory : ArrayView :=
  if h : c.Dimensions then groups h.layout else ⟨0,empty⟩

def ready : Ready Item := ⟨c.init,dim p,c.directory⟩

theorem unchanged (s : Transcript) (z : Vec Sextic) :
    Vectors.tables (c.draft s z) c.pf = Vectors.tables c.original c.pf := rfl

theorem adapt (h : c.Dimensions) (s : Transcript) (z : Vec Sextic) :
    Vectors.Dimensions (c.draft s z) c.pf p.layout.cap :=
  ⟨h.trees,h.slots,h.sizes,h.targets,h.checks⟩

theorem locked (h : c.Dimensions) (s : Transcript) (z : Vec Sextic) :
    c.directory = groups (c.adapt h s z).layout := by
  rw [directory,dite_eq_left h]
  rfl

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
