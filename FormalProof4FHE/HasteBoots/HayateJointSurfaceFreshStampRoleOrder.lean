module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampContract

@[expose] public section
/-! Match the two Rust parameter orders to the rotation and switching header encodings. -/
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

def HeaderData.roleIds (f : HeaderData) : Fin 4 → Digest :=
  ![f.key.2.1,f.mainHelper,f.key.2.2.1,f.keyHelper]

def stageOrder : Bool → List (Fin 4)
  | true => [0,0,0,0,0,1,0,0,0,0,0,2,2,2,2,2,3]
  | false => [2,2,2,2,2,3]

theorem HeaderData.ordered (f : HeaderData) (b : Bool) :
    f.stamps b = ((stageOrder b).map f.roleIds).map stampCell := by
  cases b <;> rfl

def RoleIds (mem : Heap) (ptr : Addr) (ids : Fin 4 → Digest) :=
  OuterAddr ptr ∧ ∀ i : Fin 4, (stampAddr (profileRole ptr i)).load mem = some (stampCell (ids i))

theorem RoleIds.enter (stored : RoleIds mem ptr ids)
    (copy : ambient k mem after) :
    RoleIds after (migrate push ptr) ids := by
  refine ⟨outer_push _,?_⟩
  intro i
  have moved := copy.load (a₀ := stampAddr (profileRole ptr i)) stored.1 (stored.2 i)
  rw [stamp_fixed] at moved
  exact moved

theorem RoleIds.existing (stored : RoleIds mem ptr ids)
    (held : Existing mem after) : RoleIds after ptr ids :=
  ⟨stored.1,fun i => held.load stored.1 (stored.2 i)⟩

theorem RoleIds.kept (stored : RoleIds mem ptr ids)
    (held : SavedSlots keep mem after) : RoleIds after ptr ids :=
  ⟨stored.1,fun i =>
    (held.load (a₀ := stampAddr (profileRole ptr i)) stored.1).trans (stored.2 i)⟩

theorem RoleIds.secure (stored : RoleIds mem ptr ids) (out : SecureRef true ptr)
    (held : Shielded true keep mem after) : RoleIds after ptr ids :=
  ⟨stored.1,fun i =>
    (held.load (ptr := stampAddr (profileRole ptr i)) out).trans (stored.2 i)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
