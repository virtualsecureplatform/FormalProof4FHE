module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveStacked

@[expose] public section
/-! Recover switch coefficients and interior borrows from the common stacked switch body. -/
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

theorem HeaderPacket.batch_key (values : HeaderPacket api packet fields₀)
    (many : api ≠ .direct16) (inputs : KeyPacket api packet mem)
    (at₀ : ToHeader .batched mem bucket) (saved : Loop.Wiring.Kept keep mem taken) :
    PacketFields bucket taken fields₀ .batched := by
  obtain ⟨ℓ,_,cell,ptr⟩ := inputs
  have now := (saved.allocations ℓ).trans cell
  have coeff := values.coefficients false
  rw [show (api == .direct16) = false by simpa using many] at coeff
  refine ⟨coeff.deref now (d := 234) (bucket := bucket) ?_,
    (values.carries many false).deref now (d := 235) (bucket := bucket) ?_⟩
  · refine at₀.extract (lo := 37) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    cases api <;> first | contradiction | rfl
  refine at₀.extract (lo := 39) (len := 1) ptr rfl ?_
  intro m live
  rw [←overwrite live]
  cases api <;> first | contradiction | rfl

theorem KeyOrigin.batch_header (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (values : HeaderPacket entry.api packet fields₀)
    (many : entry.api ≠ .direct16)
    (reached : ReachedTuple lib pick entry .batched mem bucket taken) :
    PacketFields bucket taken fields₀ .batched := by
  obtain ⟨_,_,_,_,_,_,reach,before,at₀,saved⟩ := reached
  have inputs := init.packet_live (solo := false) (j := 107) std read reach nofun before
    (by decide +kernel)
  exact values.batch_key many inputs at₀ saved

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
