module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampSeed

@[expose] public section
/-! Check the mutable iterator update and the element reference returned by next. -/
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

theorem foreign_writes (tr : Transition lib i j mem after)
    (pc : producer i j = some (d,fn))
    (wire : Wired i j mem xs keep)
    (read : ∀ x m (q : Request) r y, SavedSlots keep mem m → q.values = xs →
      lib.foreign i j x m q = some (r,y) → r = ans) :
    ∃ m out, SavedSlots keep mem m ∧ effects m xs ans.changes = some out ∧
      after = replace out (.localSlot d) ans.value := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,event,_,sent,placed,_⟩ := Loop.produced pc valid here
  obtain ⟨args,saved⟩ := wire.live valid here event
  have called := valid.called
  rw [event] at called
  obtain ⟨_,call⟩ := called.visible
  have stored := call.changed
  have eq := read _ _ _ _ _ saved args sent
  rw [args,eq] at stored
  rw [eq] at placed
  exact ⟨_,_,saved,stored,placed⟩

theorem StampMethods.step (installed : StampMethods lib)
    (tr : Transition lib 46 9 mem after)
    (held : mem (.localSlot 7) = iterator addr n i) :
    SavedSlots [2] mem after ∧
      after (.localSlot 7) = iterator addr n (if i < n then i+1 else i) ∧
      after (.localSlot 8) = (if i < n then stampItem addr i else stampEnd) := by
  have wire : Wired 46 9 mem [localPointer 7] [2,7] :=
    ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  obtain ⟨m,out,saved,update,placed⟩ := foreign_writes (d := 8) (fn := 723)
    (ans := stampNext addr i n) tr rfl wire (by
      intro _ m _ _ _ saved args sent
      have read := installed.advance _ _ _ _ _ sent
      have state := (saved.slot_eq (d := 7) (by decide)).trans held
      rw [args,localPointer,stampAdvance,Addr.load,state] at read
      exact (Option.some.inj read).symm)
  have kept : SavedSlots [2] mem m := saved.thin (by simp)
  rw [placed]
  rw [stampNext] at update ⊢
  split
  · rename_i hi
    rw [ite_eq_left hi] at update
    have wrote : replace m (.localSlot 7) (iterator addr n (i+1)) = out := Option.some.inj update
    rw [←wrote]
    exact ⟨(kept.write _ (by decide)).write _ (by decide),rfl,rfl⟩
  rename_i stop
  rw [ite_eq_right stop] at update
  have wrote : m = out := Option.some.inj update
  rw [←wrote]
  exact ⟨kept.write _ (by decide),(saved.slot_eq (by decide)).trans held,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
