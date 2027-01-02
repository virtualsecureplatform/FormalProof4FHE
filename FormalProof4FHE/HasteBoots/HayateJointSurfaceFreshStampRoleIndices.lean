module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleStart

@[expose] public section
/-! Check the three intermediate accumulator indices and live array slots independently. -/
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

theorem gathered_second (lib : Imports S)
    (g : Gathered mem ptr) (idx : mem (.localSlot 14) = .bits 0) :
    let m := stageMoves lib 2 mem
    SavedSlots [1,7,8,9,10,11,12] mem m ∧ m (.localSlot 13) = rolePointer ptr 0 ∧
      m (.localSlot 17) = .bits 1 ∧ (plainStep lib.cleanup 41 2 mem).map Prod.fst = some (some 4) := by
  rw [←stamp_frame g.arg g.cell,←overwrite idx]
  exact ⟨⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl⟩

theorem gathered_third (lib : Imports S)
    (g : Gathered mem ptr) (idx : mem (.localSlot 17) = .bits 1) :
    let m := stageMoves lib 4 mem
    SavedSlots [1,7,8,9,10,11,12,13] mem m ∧ m (.localSlot 16) = rolePointer ptr 0 ∧
      m (.localSlot 20) = .bits 2 ∧ (plainStep lib.cleanup 41 4 mem).map Prod.fst = some (some 6) := by
  rw [←stamp_frame g.arg g.cell,←overwrite idx]
  exact ⟨⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl⟩

theorem gathered_fourth (lib : Imports S)
    (g : Gathered mem ptr) (idx : mem (.localSlot 20) = .bits 2) :
    let m := stageMoves lib 6 mem
    SavedSlots [1,7,8,9,10,11,12,13,16] mem m ∧ m (.localSlot 19) = rolePointer ptr 0 ∧
      m (.localSlot 23) = .bits 3 ∧ (plainStep lib.cleanup 41 6 mem).map Prod.fst = some (some 8) := by
  rw [←stamp_frame g.arg g.cell,←overwrite idx]
  exact ⟨⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl⟩

structure StageSlots (mem : Heap) (ptr : Addr) : Prop extends Gathered mem ptr where
  left : mem (.localSlot 13) = rolePointer ptr 0
  middle : mem (.localSlot 16) = rolePointer ptr 0
  right : mem (.localSlot 19) = rolePointer ptr 0
  idx : mem (.localSlot 23) = .bits 3

theorem stage_slots (lib : Imports S)
    (arg : mem (.localSlot 1) = parameterRef 205)
    (cell : mem (.allocation 205) = parameterRecord ptr) :
    StageSlots (stageInputs lib mem) ptr ∧ SavedSlots [] mem (stageInputs lib mem) ∧
      (∀ post, Finishes lib 41 post (some 0) mem → Finishes lib 41 post (some 8) (stageInputs lib mem)) := by
  obtain ⟨g,first,saved,j₀⟩ := gathered_start lib arg cell
  obtain ⟨held,left,second,j₂⟩ := gathered_second lib g first
  have g₂ := g.kept held
  obtain ⟨kept,middle,third,j₄⟩ := gathered_third lib g₂ second
  have g₃ := g₂.kept (kept.thin (by simp))
  obtain ⟨last,right,idx,j₆⟩ := gathered_fourth lib g₃ third
  refine ⟨⟨g₃.kept (last.thin (by simp)),
    (last.slot_eq (by decide)).trans ((kept.slot_eq (by decide)).trans left),
    (last.slot_eq (by decide)).trans middle,right,idx⟩,
    ((saved.trans (held.thin (by simp))).trans (kept.thin (by simp))).trans
      (last.thin (by simp)),?_⟩
  intro post done
  exact (((done.plain rfl j₀).plain rfl j₂).plain rfl j₄).plain rfl j₆

theorem stage_prefix (done : Finishes lib 41 post (some 0) mem)
    (arg : mem (.localSlot 1) = parameterRef 205)
    (cell : mem (.allocation 205) = parameterRecord ptr) :
    Finishes lib 41 post (some 8) (stageInputs lib mem) ∧
      SavedSlots [] mem (stageInputs lib mem) := by
  have facts := stage_slots lib arg cell
  exact ⟨facts.2.2 _ done,facts.2.1⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
