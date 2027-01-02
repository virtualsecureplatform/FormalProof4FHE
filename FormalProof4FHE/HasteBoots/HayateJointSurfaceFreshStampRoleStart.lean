module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleKeys

@[expose] public section
/-! Compute the first six primary parameter references and initialize the bounds checks. -/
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
open Parents (Main Front)
open HayateRustUllbcEffects (base)
open Loop.Wiring (Outer)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open WhirProofBytes (Index Vec)
variable {radix : Radix} {other : Other} {data : Bool → Vec (Vec Index)} {ℓ : Nat}
    {h : HeaderSite} {v : Entry} {rs₀ : List Datum} {tgt : Datum}
open Parents (Nested Sends ambient)
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (SiteRef)
open HayateRustSource (sourceBody count)
open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
open Loop.Wiring.Prelude (okValue)
open HayateRustUllbcEval (tagOrBits)
open NativeRootMessage (Digest)
variable {m₁ m₂ m₃ m₄ m₅ : Heap} {err : Datum} {vals : List Datum}
open Loop.Wiring (Wired)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop (quiet_frame producer)
open HayateRustUllbcStore (away)
open Loop.StdLib (iterator)
variable {addr p₀ : Addr} {start stop : S} {ps₀ : List (Passage S)}
    {fn : Nat} {w : Datum} {ts : List Digest} {c : Digest}
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterAddr
variable {f : PureFn}
open Parents (outer_push Existing Foreign walk_kept retain)
variable {ids : Fin 4 → Digest} {ord : List (Fin 4)} {solo pre : Bool}
    {m₀ : Heap} {startPC : Nat}

structure Gathered (mem : Heap) (ptr : Addr) : Prop where
  arg : mem (.localSlot 1) = parameterRef 205
  cell : mem (.allocation 205) = parameterRecord ptr
  a : mem (.localSlot 7) = rolePointer ptr 0
  b : mem (.localSlot 8) = rolePointer ptr 0
  c : mem (.localSlot 9) = rolePointer ptr 0
  d : mem (.localSlot 10) = rolePointer ptr 0
  e : mem (.localSlot 11) = rolePointer ptr 0
  f : mem (.localSlot 12) = rolePointer ptr 1

theorem Gathered.kept (g : Gathered mem ptr)
    (held : SavedSlots [1,7,8,9,10,11,12] mem after) : Gathered after ptr :=
  ⟨(held.slot_eq (by decide)).trans g.arg,(held.allocations _).trans g.cell,
    (held.slot_eq (by decide)).trans g.a,(held.slot_eq (by decide)).trans g.b,
    (held.slot_eq (by decide)).trans g.c,(held.slot_eq (by decide)).trans g.d,
    (held.slot_eq (by decide)).trans g.e,(held.slot_eq (by decide)).trans g.f⟩

theorem gathered_start (lib : Imports S)
    (arg : mem (.localSlot 1) = parameterRef 205)
    (cell : mem (.allocation 205) = parameterRecord ptr) :
    let m := stageMoves lib 0 mem
    Gathered m ptr ∧ m (.localSlot 14) = .bits 0 ∧
      SavedSlots [] mem m ∧ (plainStep lib.cleanup 41 0 mem).map Prod.fst = some (some 2) := by
  rw [←stamp_frame arg cell]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
