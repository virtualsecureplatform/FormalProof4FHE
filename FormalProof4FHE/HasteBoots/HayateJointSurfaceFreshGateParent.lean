module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCapture

@[expose] public section
/-! Obtain the live gate count and transcript loan before each actual visitor call. -/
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
theorem Visitor.parent_data (g : Visitor)
    (init : KeyOrigin lib entry packet total) (nums : RotationNumbers lib pick entry total)
    (std : Loop.Wiring.Prelude.Methods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (reach : Reach lib pick entry g.parent x mem xs ans y a)
    (before : Before lib g.parent g.place (enter g.parent mem xs) after) :
    ∃ pin, g.ParentData total pin after := by
  cases g with
  | rotation =>
    have live := nums .batch _ _ _ _ _ _ 267 _ reach before (by decide)
    exact ⟨0,live.gates (by intro h; contradiction),fun neq => (neq rfl).elim⟩
  | known =>
    have frame := (init.frame (solo := false) reach (by intro h; contradiction)).1
    have live := init.storage.key_live (j := 117) frame std read before (by decide)
    obtain ⟨pin,stored⟩ := live.transcript frame
    exact ⟨pin,live.gates rfl,fun _ => stored⟩
  | extract =>
    have frame := (init.frame (solo := false) reach (by intro h; contradiction)).1
    have live := init.storage.key_live (j := 302) frame std read before (by decide)
    obtain ⟨pin,stored⟩ := live.transcript frame
    exact ⟨pin,live.gates rfl,fun _ => stored⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
