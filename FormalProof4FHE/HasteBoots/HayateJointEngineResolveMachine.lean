module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveWidth

@[expose] public section
/-! Model the map, read and extend calls in the group closure. Both hash calls run their extracted bodies. -/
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

def extendRows (m : Locals Item Unit) (k : ℕ) (span : Slot) : Reply Item Unit :=
  match (span.field 0),(span.field 1) with
  | .word l,.word r => some (.empty,m.write k
    (integers (Deferred.Init.indexes (m.slots k) ++ List.range' l (r-l))).cell)
  | _,_ => none

def engine : Machine Item Unit where
  globals := empty
  call id args m := match id,args with
    | 5,[v] | 464,[v] | 468,[v] => some (v,m)
    | 6,[.vector n f] => some (.iter n f 0,m)
    | 463,[.iter n f 0,env] => some ((selected (env.field 0) (.vector n f)).cell,m)
    | 465,[.custom (.digest ctx),.custom (.digest tree),.vector n f] =>
      (DirectoryHash.hashGroup H ctx tree ⟨n,f⟩).map (fun v => (v,m))
    | 466,[] => some ((integers []).cell,m)
    | 467,[.iter n f 0] => some (.iter n (fun j => .pair (.word j) (f j)) 0,m)
    | 469,[.ptr p] => moveNext m p
    | 470,[.custom (.digest d),.word j] => (DirectoryHash.hashSlot H d j).map fun v => (v,m)
    | 471,[.custom (.digest a),.custom (.digest b)] => some (.flag (decide (a ≠ b)),m)
    | 92,[.vector n f,.word j] => if j < n then some (f j,m) else none
    | 472,[.ptr p,x] => extendRows m p x
    | _,_ => none

def closure : Code Item Unit := ⟨Library.resolveGroup,engine H⟩

structure Capture where
  counts : ArrayView
  ctx : Digest
  roots : ArrayView
  offsets : ArrayView

def Capture.cell (e : Capture) : Slot := .data 0 fun
  | 0 => e.counts.cell
  | 1 => bytes64 e.ctx
  | 2 => e.roots.cell
  | 3 => e.offsets.cell
  | _ => .empty

def tuple (tree : Digest) (v : ArrayView) : Slot := .pair (bytes64 tree) v.cell

def start (env arg : Slot) : Site Item Unit := ⟨0,[(1,env),(2,Deferred.ok arg)],()⟩

variable (e : Capture) (tree : Digest) (tabs : ArrayView)

def callGroup (env arg : Slot) := ((closure H).normal (start env arg)).map Prod.fst

def loaded (ws : ArrayView) : Site Item Unit :=
  ⟨7,[(1,e.cell),(4,bytes64 tree),(5,tabs.cell),(6,ws.cell)],()⟩

theorem widths_loaded :
    (closure H).leads (start e.cell (tuple tree tabs))
      (loaded e tree tabs (selected e.counts.cell tabs.cell)) :=
  Code.path 4 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

def bound (d : Digest) : Site Item Unit :=
  ⟨11,[(1,e.cell),(4,bytes64 tree),(5,tabs.cell),(14,bytes64 d)],()⟩

theorem bound_loaded (ws : List Raw) :
    (closure H).leads (loaded e tree tabs (DirectoryHash.widths ws))
      (bound e tree tabs (H (groupInput ⟨e.ctx,tree,ws⟩))) := by
  let s := loaded e tree tabs (DirectoryHash.widths ws)
  let mem := fun b => (closure H).before s b 1 9
  let x : Shape := ⟨e.ctx,tree,ws⟩
  refine Code.hop 2 (m := fun b => (mem b).write 14 (bytes64 (H (groupInput x)))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (args := [bytes64 e.ctx,bytes64 tree,(DirectoryHash.widths ws).cell])
    (id := 465) 1 9 rfl rfl ?_
  have eq : DirectoryHash.hashGroup H e.ctx tree (DirectoryHash.widths ws) =
      some (bytes64 (H (groupInput x))) := by
    unfold DirectoryHash.hashGroup
    rw [DirectoryHash.group_return H x]
    rfl
  change (DirectoryHash.hashGroup H e.ctx tree (DirectoryHash.widths ws)).map
    (fun v => (v,mem b)) = _
  rw [eq]
  rfl

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
