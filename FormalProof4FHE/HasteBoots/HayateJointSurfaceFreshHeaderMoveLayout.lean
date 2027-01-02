module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveRoots

@[expose] public section
/-! Check all five tuple constructions and final borrows against the extracted instruction lists. -/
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

def HeaderSite.layout : HeaderSite → List Root
  | .direct => [.global 7,.global 5] ++ [109,110,118,119,120,121].map Root.localSlot
  | .fused => [.global 7,.localSlot 155,.global 5] ++
      [157,158,166,167,168,169,170].map Root.localSlot
  | .prefixed => .global 41 ::
      [175,177,178,179,187,188,189,190].map Root.localSlot
  | .single => [.localSlot 60,.global 5] ++ [61,62,63,64,65].map Root.localSlot
  | .batched => [.localSlot 227,.localSlot 229,.global 5] ++
      [230,231,232,233,234,235].map Root.localSlot

def HeaderSite.pack : HeaderSite → Nat
  | .direct => 12
  | .fused => 14
  | .prefixed => 12
  | .single => 33
  | .batched => 40

def HeaderSite.localTuple : HeaderSite → Nat
  | .direct => 108
  | .fused => 154
  | .prefixed => 174
  | .single => 59
  | .batched => 226

def HeaderSite.loan : HeaderSite → Nat
  | .direct => 19
  | .fused => 23
  | .prefixed => 21
  | .single => 40
  | .batched => 49

def HeaderSite.savedSlots : HeaderSite → List Nat
  | .direct => [82]
  | .fused => [142]
  | .prefixed => [148]
  | .single => []
  | .batched => [76]

def HeaderSite.checked (h : HeaderSite) :=
  (source h.site.1 h.site.2).any fun bb =>
    packedRoots h.localTuple h.layout ((bb.body.drop h.pack).take 1) &&
    ((bb.body.drop h.pack).drop 1).all (operation [h.localTuple]) &&
    bb.body.all (operation h.savedSlots) &&
    match bb.exit with
    | .call inv .. => staticTarget inv.func && inv.args.length == 3 &&
      inv.args.all (allowed (h.localTuple :: h.savedSlots))
    | _ => false

theorem header_checked (h : HeaderSite) : h.checked = true := by cases h <;> decide +kernel

theorem header_pointer (h : HeaderSite)
    (call : FixedArgs h.site.1 h.site.2 mem mid xs) :
    xs[2]? = some (localPointer h.localTuple) := by
  have moved := call.moved 2 (h.localTuple-2) (by cases h <;> rfl)
  rw [moved]
  apply congrArg some
  exact call.ops.set (idx := h.loan) (len := 2) (by cases h <;> rfl)
    (fun _ => by cases h <;> rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
