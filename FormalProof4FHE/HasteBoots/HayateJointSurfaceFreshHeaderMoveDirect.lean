module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMovePacket

@[expose] public section
/-! Read the three proof references in the direct v16 tuple from the live proof allocation. -/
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

def HeaderValue (bucket taken : Heap) (slot : Nat) (v : Datum) :=
  derefHeader taken (bucket (.localSlot slot)) = some v

def PacketFields (bucket taken : Heap) (f : HeaderData) : HeaderSite → Prop
  | .direct =>
    HeaderValue bucket taken 119 (f.coeffs true true) ∧
    HeaderValue bucket taken 120 (f.initial true) ∧
    HeaderValue bucket taken 121 (f.ends true)
  | .fused =>
    HeaderValue bucket taken 167 (f.coeffs true false) ∧
    HeaderValue bucket taken 168 (f.initial false) ∧
    HeaderValue bucket taken 169 (f.carry true) ∧
    HeaderValue bucket taken 170 (f.ends false)
  | .prefixed =>
    HeaderValue bucket taken 188 (f.coeffs true false) ∧
    HeaderValue bucket taken 189 (f.carry true) ∧
    HeaderValue bucket taken 190 (f.ends false)
  | .batched =>
    HeaderValue bucket taken 234 (f.coeffs false false) ∧
    HeaderValue bucket taken 235 (f.carry false)
  | .single => HeaderValue bucket taken 65 (f.coeffs false true)

theorem HeaderPacket.direct (values : HeaderPacket .direct16 packet fields₀)
    (inputs : Main packet .direct16 mem) (at₀ : ToHeader .direct mem bucket)
    (saved : Loop.Wiring.Kept keep mem taken) :
    PacketFields bucket taken fields₀ .direct := by
  obtain ⟨ℓ,cell,ptr⟩ := inputs.proof
  have now := (saved.allocations ℓ).trans cell
  refine ⟨(values.coefficients true).deref now (d := 119) (bucket := bucket) ?_,
    (values.initial (.inl rfl)).deref now (d := 120) (bucket := bucket) ?_,
    values.endpoints.deref now (d := 121) (bucket := bucket) ?_⟩
  · refine at₀.extract (lo := 7) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine at₀.extract (lo := 9) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  refine at₀.extract (lo := 11) (len := 1) ptr rfl ?_
  intro m live
  rw [←overwrite live]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
