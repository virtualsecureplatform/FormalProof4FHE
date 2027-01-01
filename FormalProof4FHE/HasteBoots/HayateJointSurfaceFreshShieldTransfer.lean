module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShieldScope

@[expose] public section
/-! Expose intermediate locals that establish a reference before an intervening method call. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
def plainExit (keep : List Nat) (i j : Nat) :=
  (source i j).any (fun b => shieldExit keep i j b.exit) &&
    (mutableAt i j).all (fun ps => ps.isEmpty)

theorem Storage.transfer (safe : Storage lib) (ok : reservedIn i keep = true)
    (tr : Transition lib i j mem after) (code : plainExit keep i j = true) :
    ∃ m, Locals i j mem m ∧ Shielded (inKey i) keep m after := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [plainExit,valid.hit,Option.any_some,Bool.and_eq_true] at code
  exact ⟨_,⟨_,valid.hit,valid.localRun⟩,shield_exit (safe.protects ok) safe.clean
    (no_loans code.2) code.1 valid.hit rfl valid.localRun valid.called valid.leaves⟩

def between (i j src : Nat) (pcs keep : List Nat) (back : Incoming) :=
  reservedIn i keep && uniqueFrom i back && decide (i < count) &&
    Parents.segment back (src :: pcs).reverse j src && plainExit keep i src &&
    pcs.all (plainBlock keep i) &&
    (source i j).any (fun b => b.body.all (operation keep))

theorem Storage.between_calls (safe : Storage lib) (before : Before lib i j origin mem)
    (last : Locals i j mem middle) (cert : between i j src pcs keep back = true) :
    ∃ m₀ m₁, Locals i src m₀ m₁ ∧ Shielded (inKey i) keep m₁ mem ∧
      Loop.Wiring.Kept keep mem middle := by
  simp only [between,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨ok,unique⟩,top⟩,steps⟩,stable⟩,tail⟩,ops⟩ := cert
  obtain ⟨_,_,path⟩ := before.segment unique top steps
  obtain ⟨_,first,rest⟩ := path.uncons
  obtain ⟨_,body,exited⟩ := safe.transfer ok first stable
  exact ⟨_,_,body,exited.trans (safe.walk ok rest tail),last.kept ops⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
