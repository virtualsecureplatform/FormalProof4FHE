module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampBody

@[expose] public section
/-! The next iteration holds exactly the prefix ending at the digest just read. -/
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

theorem StampMethods.tick (installed : StampMethods lib)
    (safe : Loop.Wiring.Prelude.ReadOnly lib)
    (run : Finishes lib 46 post (some 9) mem)
    (cursor : StampCursor mem addr ts i) (more : i < ts.length) :
    ∃ after, Finishes lib 46 post (some 9) after ∧ StampCursor after addr ts (i+1) := by
  obtain ⟨m₁,next,run⟩ := run.step (pc := some 10) (fun _ => rfl)
  obtain ⟨held,state,item⟩ := installed.step next cursor.state
  rw [ite_eq_left more] at state item
  have good := run.plain (pc := some 12) rfl (by rw [←overwrite item]; rfl)
  have check : SavedSlots [2,7,8] m₁ (resultMem lib.cleanup 46 10 m₁) := by
    rw [←overwrite item]
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have ready := (cursor.data.kept held).kept check
  have vec := (check.slot_eq (d := 2) (by decide)).trans
    ((held.slot_eq (by decide)).trans cursor.buffer)
  obtain ⟨_,back,saved,extended,tag⟩ := installed.push_digest safe good ready
    (List.getElem?_eq_getElem more) ((check.slot_eq (by decide)).trans item) vec
  obtain ⟨_,rest,last⟩ := stamp_back back tag
  refine ⟨_,rest,(ready.kept saved).kept last,more,?_,?_⟩
  · exact (last.slot_eq (by decide)).trans ((saved.slot_eq (by decide)).trans
      ((check.slot_eq (by decide)).trans state))
  rw [List.take_succ_eq_append_getElem more,List.map_append,List.map_singleton]
  exact (last.slot_eq (by decide)).trans extended

theorem StampMethods.exhausted (installed : StampMethods lib)
    (run : Finishes lib 46 post (some 9) mem)
    (cursor : StampCursor mem addr ts ts.length) :
    post (.localSlot 0) = okValue 300 (.vector (ts.map stampCell)) := by
  obtain ⟨m₁,next,run⟩ := run.step (pc := some 10) (fun _ => rfl)
  obtain ⟨held,_,item⟩ := installed.step next cursor.state
  rw [ite_eq_right (Nat.lt_irrefl _)] at item
  have done := run.plain (pc := some 11) rfl (by rw [←overwrite item]; rfl)
  have check : SavedSlots [2] m₁ (resultMem lib.cleanup 46 10 m₁) := by
    rw [←overwrite item]
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have vec := ((held.trans check).slot_eq (by decide)).trans cursor.buffer
  rw [List.take_length] at vec
  have result := done.plain (pc := none) rfl (by rw [←overwrite vec]; rfl)
  rw [result.end_state,←overwrite vec]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
