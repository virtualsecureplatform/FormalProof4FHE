module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampMethods

@[expose] public section
/-! Initialize the exact cursor and empty digest vector from the borrowed slice. -/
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

theorem ReadOnlyAt.wired (installed : ReadOnlyAt lib i j f)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : Wired i j mem xs keep) (fresh : d ∉ keep)
    (read : ∀ m, SavedSlots keep mem m → f m xs = some val) :
    SavedSlots keep mem after ∧ after (.localSlot d) = val := by
  obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := tr
  obtain ⟨ev,call,put⟩ := read_only_call installed valid num pc
  obtain ⟨args,kept⟩ := wire.live valid num call.event
  have got := call.value
  rw [args] at got
  exact ⟨put.symm ▸ kept.write _ fresh,call.stored.trans (Option.some.inj (got.symm.trans
    (read _ kept)))⟩

theorem ReadOnlyAt.saved (installed : ReadOnlyAt lib i j f)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (free : keeps keep i j = true) (fresh : d ∉ keep) :
    SavedSlots keep mem after ∧ ∃ mid ev, PreparedAt i j mem mid ev ∧
      f ev.taken ev.request.values = some (after (.localSlot d)) := by
  obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := tr
  obtain ⟨ev,call,put⟩ := read_only_call installed valid num pc
  obtain ⟨_,args⟩ := prepared_at valid num call.event
  refine ⟨put.symm ▸ (args.saved _ free).write _ fresh,_,_,args,?_⟩
  rw [call.stored]
  exact call.value

structure StampCursor (mem : Heap) (p : Addr) (ts : List Digest) (i : Nat) : Prop where
  data : StampSlice mem p ts
  count : i ≤ ts.length
  state : mem (.localSlot 7) = iterator p ts.length i
  buffer : mem (.localSlot 2) = .vector ((ts.take i).map stampCell)

theorem StampMethods.seed (installed : StampMethods lib)
    (done : Finishes lib 46 post (some 0) mem)
    (ref : mem (.localSlot 1) = .pointer addr (some ts.length))
    (stored : StampSlice mem addr ts) :
    ∃ after, Finishes lib 46 post (some 9) after ∧ StampCursor after addr ts 0 := by
  obtain ⟨m₁,len,rest⟩ := done.step (pc := some 2) (fun _ => rfl)
  obtain ⟨m₂,reserve,rest⟩ := rest.step (pc := some 4) (fun _ => rfl)
  obtain ⟨m₃,iter,rest⟩ := rest.step (pc := some 6) (fun _ => rfl)
  have first := (installed.length.saved len (d := 3) (fn := 720)
    (keep := [1]) rfl rfl (by decide)).1
  obtain ⟨second,_,_,_,read⟩ := installed.reserve.saved reserve (d := 2) (fn := 721)
    (keep := [1]) rfl rfl (by decide)
  have empty : m₂ (.localSlot 2) = .vector [] := (Option.some.inj read).symm
  have slice := ((first.trans second).slot_eq List.mem_cons_self).trans ref
  have send : Wired 46 4 m₂ [.pointer addr (some ts.length)] [2] := by
    rw [←overwrite slice]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  obtain ⟨third,state⟩ := installed.iter.wired iter (d := 5) (fn := 722)
    (val := iterator addr ts.length 0) rfl send (by decide) (fun _ _ => rfl)
  have next := rest.plain (pc := some 9) rfl (by rw [←overwrite state]; rfl)
  have init : SavedSlots [2] m₃ (resultMem lib.cleanup 46 6 m₃) := by
    rw [←overwrite state]
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  refine ⟨_,next,(((stored.kept first).kept second).kept third).kept init,Nat.zero_le _,?_,
    ((third.trans init).slot_eq List.mem_cons_self).trans empty⟩
  rw [←overwrite state]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
