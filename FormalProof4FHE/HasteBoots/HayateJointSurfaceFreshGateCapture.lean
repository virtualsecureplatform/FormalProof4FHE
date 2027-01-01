module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateArgs

@[expose] public section
/-! Check the captures constructed at each parent call and their relocated allocation addresses. -/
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
set_option maxHeartbeats 8600000
set_option maxRecDepth 96000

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
open HayateRustMir (events Tick SiteRef Callee)
open HayateRustFlow (Follows Event)
open HayateRustSimulation (events_append)
open HayateRustCalls (Call)
variable {D α : Type} {mark : D} {labelOf : Passage S → D}
    {ref : SiteRef} {flag : Bool} {a : Call α}
    {pick : Decode α S} {entry : Input α S}
open Parents (localPointer Prepared)
open Loop.Wiring.Prelude (Methods Radix Other)
open HayateRustVerifiers (role)
variable {packet : Datum} {radix : Radix} {other : Other} {v : HayateRustEntry.Entry}
    {pin : Nat}
theorem Visitor.capture (prep : Prepared g.parent g.place mem mid taken xs)
    (known : g.ParentData total pin mem) :
    value push (taken (.localSlot (closureSlot g.callback))) =
      captured g.tag (atTranscript pin g) g.extra := by
  have saved := (prep.hold [closureSlot g.callback] (by cases g <;> rfl)).slot_eq
    List.mem_cons_self
  rw [saved]
  cases g with
  | rotation =>
    have built : mid (.localSlot 368) =
        .data 211 none [localPointer 145,localPointer 68] :=
      prep.body.set (idx := 34) (len := 4) rfl (fun _ => rfl)
    change value push (mid (.localSlot 368)) = _
    rw [built]
    rfl
  | known =>
    have built : mid (.localSlot 244) = .data 647 none [transcriptRef pin] := by
      apply prep.body.extract (lo := 18) (len := 2) (known.stored (by intro h; contradiction)) rfl
      intro m live
      rw [←overwrite live]
      rfl
    change value push (mid (.localSlot 244)) = _
    rw [built]
    rfl
  | extract =>
    have built : mid (.localSlot 443) = .data 650 none [transcriptRef pin] := by
      apply prep.body.extract (lo := 30) (len := 2) (known.stored (by intro h; contradiction)) rfl
      intro m live
      rw [←overwrite live]
      rfl
    change value push (mid (.localSlot 443)) = _
    rw [built]
    rfl

theorem Visitor.loaded (prep : Prepared g.parent g.place mem mid taken xs)
    (known : g.ParentData total pin mem) (fit : total < 2^64)
    (arity : xs.length = (sourceBody g.method).arity) :
    g.Loaded total (atTranscript pin g) g.extra (enter g.method taken xs) :=
  ⟨⟨MachineCode.arg arity (count_arg prep known.gates),fit⟩,MachineCode.arg arity (closure_arg prep),
    (mirror _ _ _ (.localSlot (closureSlot g.callback))).trans (capture prep known),g.distinct pin⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
