module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveCollect

@[expose] public section
/-! Interpret the release Directory::resolve body with a typed boundary at the shared allocation routine. The boxed singleton uses a fresh location outside the frame. -/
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

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

open HayateRustGroups (Packed)
namespace Outer

structure Args where
  trees : ArrayView
  slots : ArrayView
  sizes : ArrayView
  ctx : Digest
  roots : ArrayView
  counts : ArrayView

def Args.directory (x : Args) := triple x.trees.cell x.slots.cell x.sizes.cell
def Args.pack (x : Args) := [x.trees.cell,x.slots.cell,x.sizes.cell]
def Args.entry (x : Args) : Site Item Unit :=
  ⟨0,[(1,x.directory),(2,bytes64 x.ctx),(3,x.roots.cell),(4,x.counts.cell)],()⟩

def fresh := Library.resolve.locals.length
def alloc (m : Locals Item Unit) : Reply Item Unit :=
  some (.pair (.pair (.ptr fresh) .empty) .empty,m.write fresh
    (.pair .empty (.pair (.pair .empty .empty) .empty)))

def singleton (m : Locals Item Unit) (v : Slot) : Option (Slot × Locals Item Unit) := do
  let .ptr k := (v.field 0).field 0 | none
  let .vector 1 fetch := (m.slots k).select [1,0,0] | none
  let .word n := fetch 0 | none
  some ((integers [n]).cell,m.write k .empty)

def groups : Option Packed → Slot
  | some gs => Deferred.ok (Index.list gs).cell
  | none => wrong

def add (x y : ℕ) : Slot :=
  if x + y < 2^64 then .present (.word (x+y)) else .absent

def machine (x : Args) (out : Option Packed) : Machine Item Unit where
  globals := empty
  call id args m := match id,args with
    | 56,[.vector n _] | 79,[.vector n _] | 80,[.vector n _] | 90,[.vector n _] => some (.word n,m)
    | 70,[v] | 81,[v] | 84,[v] | 89,[v] => some (v,m)
    | 82,vs => Engine.checked vs x.pack (some (groups out,m))
    | 83,[.data 0 f] | 96,[.data 0 f] => some (.data 0 f,m)
    | 83,[.data 1 f] | 96,[.data 1 f] => some (.present (.data 1 f),m)
    | 85,[] => alloc m
    | 86,[v] => singleton m v
    | 87,[.vector n get] => some (.iter n get 0,m)
    | 88,[.ptr p] => moveNext m p
    | 91,[v,env] => some (.pair env v,m)
    | 92,[.vector n get,.word i] => if i < n then some (get i,m) else none
    | 93,[v] => (Index.collect H (v.field 0) (v.field 1)).map fun z => (z,m)
    | 94,[.word n,.word k] => some (add n k,m)
    | 95,[.data 1 f,_] => some (Deferred.ok (f 0),m)
    | 95,[.data 0 _,err] => some (.present err,m)
    | 97,[.ptr p,v] => Source.push m p v
    | _,_ => none

def code (x : Args) (out : Option Packed) : Code Item Unit := ⟨Library.resolve,machine H x out⟩
def run (x : Args) (out : Option Packed) := ((code H x out).normal x.entry).map Prod.fst

theorem fresh_eq : fresh = 79 := rfl

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
