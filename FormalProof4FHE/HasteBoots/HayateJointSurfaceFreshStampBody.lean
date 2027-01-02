module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampPush

@[expose] public section
/-! Carry the digest, iterator and vector through the successful branch and loop back edge. -/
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

theorem StampMethods.push_digest (installed : StampMethods lib)
    (safe : Loop.Wiring.Prelude.ReadOnly lib)
    (run : Finishes lib 46 post (some 12) mem)
    (stored : StampSlice mem addr ts) (hit : ts[i]? = some c)
    (item : mem (.localSlot 8) = stampItem addr i)
    (vec : mem (.localSlot 2) = .vector vals) :
    ∃ after, Finishes lib 46 post (some 19) after ∧ SavedSlots [7] mem after ∧
      after (.localSlot 2) = .vector (vals ++ [stampCell c]) ∧
      after (.localSlot 16) = okValue 485 (stampCell c) := by
  obtain ⟨m₁,context,run⟩ := run.step (pc := some 14) (fun _ => rfl)
  obtain ⟨m₂,branch,run⟩ := run.step (pc := some 15) (fun _ => rfl)
  obtain ⟨held,ref,result⟩ := installed.read context stored hit item
  have saved : SavedSlots [2,7,14] m₁ m₂ := branch.kept safe (by decide +kernel)
  have tag : m₂ (.localSlot 16) = okValue 485 (stampCell c) := by
    apply branch.observed
    intro _ _ _
    rw [←overwrite result]
    rfl
  have next := run.plain (pc := some 16) rfl (by rw [←overwrite tag]; rfl)
  let m₃ := resultMem lib.cleanup 46 15 m₂
  have passed : SavedSlots [2,7,14,16] m₂ m₃ := by
    unfold m₃
    rw [←overwrite tag]
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have all := saved.trans (passed.thin (by simp))
  have prior := held.trans (all.thin (by simp))
  obtain ⟨m₄,push,tail⟩ := next.step (pc := some 19) (fun _ => rfl)
  obtain ⟨last,buffer⟩ := installed.push push ((prior.slot_eq (by decide)).trans vec)
    ((all.slot_eq (by decide)).trans ref) ((passed.slot_eq (by decide)).trans tag)
  exact ⟨_,tail,(prior.thin (by simp)).trans (last.thin (by simp)),buffer,
    (last.slot_eq (by decide)).trans ((passed.slot_eq (by decide)).trans tag)⟩

theorem stamp_back (run : Finishes lib 46 post (some 19) mem)
    (tag : mem (.localSlot 16) = okValue 485 (stampCell c)) :
    ∃ after, Finishes lib 46 post (some 9) after ∧ SavedSlots [2,7] mem after := by
  have next := run.plain (pc := some 21) rfl (by rw [←overwrite tag]; rfl)
  refine ⟨_,next.plain rfl rfl,?_⟩
  rw [←overwrite tag]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
