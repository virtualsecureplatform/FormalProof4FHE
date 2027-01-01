module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitor

@[expose] public section
/-! Protect the callback, bound and current index across loop bookkeeping. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
def Visitor.stable := [3,7,10,11,15]

def Visitor.control := [0,2,17]

theorem Visitor.plain (g : Visitor) :
    inKey g.method = false ∧
    reservedIn g.method [1,4,7] = true ∧ reservedIn g.method [1,4] = true ∧
    stable.all (plainBlock [1,4,7] g.method) = true ∧
    control.all (plainBlock [1,4] g.method) = true := by
  cases g <;> decide +kernel

theorem Visitor.held (safe : Storage lib) (tr : Transition lib g.method j mem after)
    (live : j ∈ stable) : Saved [1,4,7] g.cell mem after := by
  have hold := safe.step g.plain.2.1 tr (List.all_eq_true.mp g.plain.2.2.2.1 j live)
  rw [g.plain.1] at hold
  exact .of_shield _ hold

theorem Visitor.kept (safe : Storage lib) (tr : Transition lib g.method j mem after)
    (live : j ∈ control) : Saved [1,4] g.cell mem after := by
  have hold := safe.step g.plain.2.2.1 tr (List.all_eq_true.mp g.plain.2.2.2.2 j live)
  rw [g.plain.1] at hold
  exact .of_shield _ hold

structure Visitor.Loaded (g : Visitor) (total transcript : Nat) (tail : List Datum) (mem : Heap) :
    Prop where
  length : RegisterWord mem 1 total
  ref : mem (.localSlot 4) = allocated g.cell
  fields : mem (.allocation g.cell) = captured g.tag transcript tail
  diff : g.cell ≠ transcript

theorem Visitor.Loaded.next (h : g.Loaded total transcript tail mem)
    (live : Saved [1,4] g.cell mem after) : g.Loaded total transcript tail after :=
  ⟨⟨(live.slot _ (by decide)).trans h.length.1,h.length.2⟩,
    (live.slot _ (by decide)).trans h.ref,live.allocation.trans h.fields,h.diff⟩

theorem Visitor.Loaded.save (h : g.Loaded total transcript tail mem)
    (index : RegisterWord mem 7 n) (live : Saved [1,4,7] g.cell mem after) :
    g.Loaded total transcript tail after ∧ RegisterWord after 7 n :=
  ⟨h.next (live.thin (by simp [List.mem_cons])),(live.slot 7 (by decide)).trans index.1,index.2⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
