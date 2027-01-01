module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowHistory

@[expose] public section
/-! Establish separation for mutable transcript loans in direct and stacked lookup checks. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
open Parents (readPart)
variable {tx m : Nat} {F : Heap → Prop} {raw₀ : Datum}
structure RowLive (i ℓ tx : Nat) (mem : Heap) : Prop where
  proof : atRow (rowSlot i) ℓ mem
  transcript : mem (.localSlot 1) = txCell tx
  separate : tx ≠ ℓ

def rowLocals (i : Nat) := [1,rowSlot i]

theorem RowLive.kept (start : RowLive i ℓ tx mem)
    (held : RowKept (rowLocals i) ℓ mem after) :
    RowLive i ℓ tx after :=
  ⟨held.address (by simp [rowLocals]) start.proof,
    (held.slot_eq List.mem_cons_self).trans start.transcript,start.separate⟩

theorem row_loan (arg : carries i j 0 d = true)
    (site : mutableAt i j = some [.arg 0])
    (load : ∀ m, Locals i j mem m → m (.localSlot d) = txCell tx)
    (free : tx ≠ ℓ) : RowLoans i j ℓ keep mem := by
  intro loans hit mid taken xs prep p live
  cases Option.some.inj (site.symm.trans hit)
  cases List.mem_singleton.mp live
  have ref := (prep.argument 0 d arg).trans (congrArg some (load _ prep.body))
  simp [rowLoan,follow,ref,txCell,Datum.present,Datum.target,staysOff,base,rowTarget,
    Ne.symm free]

theorem RowLive.immediate (entry₀ : RowLive i ℓ tx mem)
    (arg : carries i j 0 d = true) (site : mutableAt i j = some [.arg 0])
    (away : apart i j off 1 1 d = true)
    (load : ∀ m : Heap, m (.localSlot 1) = txCell tx →
      readPart i j off 1 d m = some (txCell tx)) :
    RowLoans i j ℓ keep mem :=
  row_loan arg site (fun _ ops => ops.extract entry₀.transcript away load) entry₀.separate

theorem RowLive.earlier (entry₀ : RowLive i ℓ tx mem)
    (safe : RowStorage lib) (prior : Parents.History lib i j origin mem F)
    (hold : ∀ m, F m → RowLive i ℓ tx m)
    (arg : carries i j 0 d = true) (site : mutableAt i j = some [.arg 0])
    (cert : rowSegment i j src pcs d (rowBack i) = true)
    (away : apart i src off 1 1 d = true)
    (load : ∀ m : Heap, m (.localSlot 1) = txCell tx →
      readPart i src off 1 d m = some (txCell tx)) :
    RowLoans i j ℓ keep mem :=
  row_loan arg site (fun _ ops => safe.relay ops prior (fun _ h =>
    ⟨(hold _ h).proof,(hold _ h).transcript⟩) cert away load) entry₀.separate

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
