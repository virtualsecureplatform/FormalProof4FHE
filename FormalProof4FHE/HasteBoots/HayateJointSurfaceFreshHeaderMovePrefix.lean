module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveVisit

@[expose] public section
/-! Read one selected assignment before the aggregate and check both sides of its lifetime. -/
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
open HayateRustUllbc renaming Operand → RustOperand, Step → RustStep
open HayateRustUllbcBranchReads (present)
open Parents (localPointer)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {α : Type} {ops : List RustOperand} {rs : List Root} {reg : Nat} {site₀ : HeaderSite}
    {bucket : Heap} {pick : Decode α S} {entry : Input α S} {a : Call α}
    {packet : Datum} {api : Surface} {b : Bool} {fields₀ : HeaderData}

def headerApart (h : HeaderSite) (lo len src dst : Nat) :=
  (source h.site.1 h.site.2).any fun bb =>
    let body := bb.body.take h.pack
    (body.take lo).all (operation [src]) &&
    ((body.drop lo).drop len).all (operation [dst]) &&
    ((body.drop lo).take len).length == len

def preRead (h : HeaderSite) (lo len d : Nat) (mem : Heap) : Option Datum := do
  let bb ← source h.site.1 h.site.2
  let last ← localSteps (((bb.body.take h.pack).drop lo).take len) mem
  return last (.localSlot d)

theorem ToHeader.extract {lo len src dst : Nat} {out : Datum}
    (ok : ToHeader site₀ mem bucket) (arg : mem (.localSlot src) = r)
    (safe : headerApart site₀ lo len src dst = true)
    (result : ∀ m : Heap, m (.localSlot src) = r → preRead site₀ lo len dst m = some out) :
    bucket (.localSlot dst) = out := by
  obtain ⟨bb,hit,run⟩ := ok
  simp only [headerApart,hit,Option.any_some,Bool.and_eq_true] at safe
  obtain ⟨left,init,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := lo) run
  obtain ⟨right,selected,last⟩ := Loop.Wiring.Scratch.splitSteps (n := len) rest
  specialize result left (((locals_kept init safe.1.1).slot_eq List.mem_cons_self).trans arg)
  simp only [preRead,hit,Option.bind_eq_bind,Option.bind_some,selected,pure,
    Option.some.injEq] at result
  exact ((locals_kept last safe.1.2).slot_eq List.mem_cons_self).trans result

theorem ToHeader.fixed {lo len dst : Nat} (ok : ToHeader site₀ mem bucket)
    (safe : headerApart site₀ lo len 2 dst = true)
    (result : ∀ m : Heap, preRead site₀ lo len dst m = some r) : bucket (.localSlot dst) = r :=
  ok.extract (r := mem (.localSlot 2)) rfl safe (fun m _ => result m)

theorem ToHeader.kept (ok : ToHeader site₀ mem bucket)
    (safe : (source site₀.site.1 site₀.site.2).any
      (fun b => (b.body.take site₀.pack).all (operation keep)) = true) :
    Loop.Wiring.Kept keep mem bucket := by
  obtain ⟨bb,hit,run⟩ := ok
  simp only [hit,Option.any_some] at safe
  exact locals_kept run safe

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
