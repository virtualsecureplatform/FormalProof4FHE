module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveDirect

@[expose] public section
/-! Read v16 and v17 proof fields at their distinct coefficient and carry offsets. -/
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

theorem HeaderPacket.fused (values : HeaderPacket .batch16 packet fields₀)
    (inputs : Main packet .batch16 mem) (at₀ : ToHeader .fused mem bucket)
    (saved : Loop.Wiring.Kept keep mem taken) :
    PacketFields bucket taken fields₀ .fused := by
  obtain ⟨ℓ,cell,ptr⟩ := inputs.proof
  have now := (saved.allocations ℓ).trans cell
  refine ⟨(values.coefficients true).deref now (d := 167) (bucket := bucket) ?_,
    (values.initial (.inr rfl)).deref now (d := 168) (bucket := bucket) ?_,
    (values.carries (by decide) true).deref now (d := 169) (bucket := bucket) ?_,
    values.endpoints.deref now (d := 170) (bucket := bucket) ?_⟩
  · refine at₀.extract (lo := 7) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine at₀.extract (lo := 9) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine at₀.extract (lo := 11) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine at₀.extract (lo := 13) (len := 1) ptr rfl ?_
    intro m live
    rw [←overwrite live]
    rfl

theorem HeaderPacket.prefixed (values : HeaderPacket api packet fields₀)
    (inputs : Main packet api mem) (at₀ : ToHeader .prefixed mem bucket)
    (pre : Parents.PrefixSurface api) (saved : Loop.Wiring.Kept keep mem taken) :
    PacketFields bucket taken fields₀ .prefixed := by
  rcases pre with h|h <;> subst api
  all_goals
    obtain ⟨ℓ,cell,ptr⟩ := inputs.proof
    have now := (saved.allocations ℓ).trans cell
    refine ⟨(values.coefficients true).deref now (d := 188) (bucket := bucket) ?_,
      (values.carries (by decide) true).deref now (d := 189) (bucket := bucket) ?_,
      values.endpoints.deref now (d := 190) (bucket := bucket) ?_⟩
    · refine at₀.extract (lo := 7) (len := 1) ptr rfl ?_
      intro m live
      rw [←overwrite live]
      rfl
    · refine at₀.extract (lo := 9) (len := 1) ptr rfl ?_
      intro m live
      rw [←overwrite live]
      rfl
    · refine at₀.extract (lo := 11) (len := 1) ptr rfl ?_
      intro m live
      rw [←overwrite live]
      rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
