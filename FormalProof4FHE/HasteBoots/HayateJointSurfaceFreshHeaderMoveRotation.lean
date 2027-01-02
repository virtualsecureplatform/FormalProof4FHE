module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveBatchKey

@[expose] public section
/-! Preserve the proof allocation through each role's entry and the header call. -/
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

theorem KeyOrigin.rotation_header (init : KeyOrigin lib entry packet k)
    (values : HeaderPacket entry.api packet fields₀)
    (reached : ReachedTuple lib pick entry (headerSite true entry.api.kind) mem bucket taken) :
    PacketFields bucket taken fields₀ (headerSite true entry.api.kind) := by
  obtain ⟨_,_,_,_,_,_,reach,before,at₀,saved⟩ := reached
  have method : (headerSite true entry.api.kind).site.1 = role true entry.api.kind := by
    cases entry.api <;> rfl
  rw [method] at reach before
  have inputs := init.rotation_live reach before (by cases entry.api <;> decide +kernel)
  generalize entry.api = api at values inputs at₀ saved ⊢
  cases api with
  | direct16 => exact values.direct inputs at₀ saved
  | batch16 => exact values.fused inputs at₀ saved
  | nand17 => exact values.prefixed inputs at₀ (.inl rfl) saved
  | wired17 => exact values.prefixed inputs at₀ (.inr rfl) saved

theorem KeyOrigin.stacked_header (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (values : HeaderPacket entry.api packet fields₀)
    (batch : entry.api ≠ .direct16)
    (reached : ReachedTuple lib pick entry (headerSite false entry.api.kind) mem bucket taken) :
    PacketFields bucket taken fields₀ (headerSite false entry.api.kind) := by
  have site : headerSite false entry.api.kind = .batched := by
    cases eq : entry.api <;> first | rfl | exact False.elim (batch eq)
  rw [site] at reached ⊢
  exact init.batch_header std read values batch reached

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
