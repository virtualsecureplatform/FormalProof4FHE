module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMovePrefix

@[expose] public section
/-! Specify every proof allocation field used in a rotation or switch header. -/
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

def coefficientAddr (api : Surface) (b : Bool) (ℓ : Nat) :=
  (roleAddr api b ℓ).field (.adt (roleType api b) none)
    (if b then match api with | .direct16 | .batch16 => 1 | _ => 2 else 0)

def borrowAddr (api : Surface) (b : Bool) (ℓ : Nat) :=
  (decompositionAddr api b ℓ).field (.adt (decompositionType api) none) 0

def initialAddr (api : Surface) (ℓ : Nat) :=
  (Parents.rotation api ℓ).field (.adt (Parents.tagFor api) none) 2

def endpointAddr (api : Surface) (ℓ : Nat) :=
  (Parents.rotation api ℓ).field (.adt (Parents.tagFor api) none) 3

def HeaderData.coeffs (d : HeaderData) (b single : Bool) :=
  let rs := if b then d.arrays.main else d.arrays.key
  if single then headerList rootWord (rs.headD []) else headerGrid rs

def HeaderData.carry (d : HeaderData) (b : Bool) :=
  headerGrid (if b then d.arrays.mainBorrow else d.arrays.keyBorrow)

def HeaderData.initial (d : HeaderData) (single : Bool) :=
  if single then rootWord (d.arrays.initial.headD default)
  else headerList rootWord d.arrays.initial

def HeaderData.ends (d : HeaderData) (single : Bool) :=
  if single then d.endpoints.headD .vacant else Datum.vector d.endpoints

def InHeaderPacket (packet : Datum) (path : Nat → Addr) (cell : Datum) :=
  ∀ ℓ mem, mem (Root.allocation ℓ) = packet → (path ℓ).load mem = some cell

structure HeaderPacket (api : Surface) (packet : Datum) (d : HeaderData) : Prop where
  coefficients : ∀ b, InHeaderPacket packet (coefficientAddr api b) (d.coeffs b (api == .direct16))
  initial : api = .direct16 ∨ api = .batch16 →
    InHeaderPacket packet (initialAddr api) (d.initial (api == .direct16))
  endpoints : InHeaderPacket packet (endpointAddr api) (d.ends (api == .direct16))
  carries : api ≠ .direct16 → ∀ b, InHeaderPacket packet (borrowAddr api b) (d.carry b)

theorem InHeaderPacket.deref {path : Nat → Addr} (atPacket : InHeaderPacket packet path tgt)
    (located : taken (.allocation ℓ) = packet)
    (ref : bucket (.localSlot d) = .pointer (path ℓ) none) :
    derefHeader taken (bucket (.localSlot d)) = some tgt := by
  rw [ref]
  exact atPacket ℓ taken located

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
