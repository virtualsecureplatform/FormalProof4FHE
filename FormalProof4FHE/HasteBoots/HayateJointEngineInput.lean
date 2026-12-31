module
public import FormalProof4FHE.HasteBoots.HayateJointEnginePlay

@[expose] public section
/-! Typed inputs to the deferred library body. Scalar
coordinates are kept as words in the proof fields, including
noncanonical representatives. Each array retains its own length. -/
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

open HayateDeferredBytes (Question Evaluations)
open NativeUsizeMessage (Usize)
open WhirMultiProof (Raw)

structure Context (p : HayateReadRows.Plan r) where
  W : World
  parent : Transcript
  setup : Setup
  role : ℕ
  width : Fin 1024
  size : r = width.val+1
  fit : p.layout.cap < 2^64
  u : Input p
  pf : Vectors.Proof

inductive Item where
  | code (a : Setup) (main : Bool)
  | parent (s : Transcript)
  | child (owner s : Transcript)
  | digest (d : Digest)
  | scalar (s : Sextic)
  | field (x : K)
  | question (q : Question)
  | term (table row : ℕ) (scale : K)
  | auth (u : Vectors.Authentication)

abbrev Slot := Cell Item
abbrev ArrayView := Slice Item

def put (v : Sextic) : Slot := .custom (.scalar v)
def elem (x : K) : Slot := .custom (.field x)
def bytes64 (d : Digest) : Slot := .custom (.digest d)
def items {A : Type} (put : A → Slot) (v : Vec A) := ofList put v.val
def ints {m : ℕ} (v : Vec (Fin m)) := items (Cell.word ∘ Fin.val) v
def questions (v : Vec Question) := items (Cell.custom ∘ Item.question) v
def lanes (v : Vec (Vec (Vec Raw))) :=
  items (fun ys => (items (fun xs => (items (Cell.word ∘ Fin.val) xs).cell) ys).cell) v
def evaluations (v : Evaluations) := items (fun xs => (lanes xs).cell) v

def optional (n : Option Usize) : Slot :=
  match n with
  | some m => .present (.word m.val)
  | none => .absent

def dir (d : Vectors.Descriptors) : Slot :=
  triple (items bytes64 d.trees).cell (ints d.slots).cell (ints d.sizes).cell

def coeff (p : Sextic × Sextic) : Slot :=
  .vector 2 fun j => if j = 0 then put p.1 else put p.2

def packed (v : Vectors.Authentication) : Slot :=
  .data 0 fun i => if i = 0 then .custom (.auth v) else .empty

def empty : ℕ → Slot := fun _ => .empty

def root (d : Digest) : Slot := .data 0 fun i => if i = 0 then bytes64 d else .empty
def liftRow (l : HayateDeferredBytes.Layout) : Slot :=
  .pair (.word l.1.val) (items optional l.2).cell
def liftFields : ℕ → Slot := fun i => if i = 2 then .word 8 else .empty

def logical (p : HayateReadRows.Plan r) := if p.layout.lift then 18 else 8
def inner (p : HayateReadRows.Plan r) : Slot :=
  if p.layout.lift then Deferred.lifted 3 liftFields else .absent

namespace Context
variable (c : Context p)

def input := c.u.source c.pf

def stageAt (j : HayateDeferredStages.Slot c.input) : Slot :=
  .data 0 fun
    | 0 => (ints (HayateDeferredLayout.sub c.u.claim.1 j.val)).cell
    | 1 => (questions (HayateDeferredStages.queries c.input j)).cell
    | 2 => (lanes (HayateDeferredStages.original c.input j)).cell
    | 3 => optional (HayateDeferredStages.ntt c.input j)
    | _ => .empty

def layout : ArrayView := match c.u.layouts with
  | some maps => ofList liftRow (List.ofFn maps)
  | none => ⟨0,empty⟩

def layouts : Slot := if p.layout.lift then .present c.layout.cell else .absent
def suggested : Slot := if c.u.explicit then .present c.layout.cell else .absent

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
