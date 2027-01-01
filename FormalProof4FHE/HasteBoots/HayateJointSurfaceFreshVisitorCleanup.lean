module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorResidual

@[expose] public section
/-! Preserve the failure discriminant through the switch, drop and return. -/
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
theorem no_call_import (no : (source i j).any (fun b => quiet b.exit) = true) :
    ImportAt lib i j false keep := by
  rintro _ _ _ _ _ ⟨_,_,_,_,⟨_,_,hit,_,term⟩,_⟩
  rw [hit,Option.any_some,term] at no
  contradiction

theorem Visitor.cleanup (safe : Storage lib) (tr : Transition lib g.method j mem after)
    (block : j = 16 ∨ j = 18) : after (.localSlot 0) = mem (.localSlot 0) := by
  have static : plainBlock [0] g.method j = true ∧
      (source g.method j).any (fun b => quiet b.exit) = true := by
    rcases block with rfl | rfl <;> cases g <;> decide +kernel
  obtain ⟨check,empty⟩ := Bool.and_eq_true_iff.mp static.1
  exact (shield_transition tr (no_call_import static.2) safe.clean (no_loans empty) check).slot
    List.mem_cons_self

theorem Visitor.return_slot (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (pos : p.number = 19) : p.after (.localSlot 0) = p.mem (.localSlot 0) := by
  have checked : (source g.method 19).any (fun b => b.body.all (operation [0]) &&
      match b.exit with | .ret => true | _ => false) = true := by cases g <;> rfl
  rw [←pos,valid.hit,Option.any_some,Bool.and_eq_true] at checked
  obtain ⟨ops,ret⟩ := checked
  have eq := (terminal_effect valid.called valid.leaves (by
    cases e : p.raw.exit <;> rw [e] at ret <;> contradiction)).2
  rw [eq]
  exact (locals_kept valid.localRun ops).slot_eq List.mem_cons_self

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
