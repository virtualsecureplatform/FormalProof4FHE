module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownShape

@[expose] public section
/-! Follow the point reply across map_err and the actual return to the enclosing switch verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open HayateRustUllbcExit (leave)
variable {p : Passage S} {ev : Receipt} {ps : List (Passage S)}

theorem child_receipt (ok : p.Valid (handler lib fuel depth) lib.cleanup i)
    (pc : p.number = j) (event : p.event = some ev)
    (sig : childDest i j = some (k,d)) : p.after (.localSlot d) = ev.answer.value := by
  subst j
  simp only [childDest,ok.hit,Option.bind_eq_bind,Option.bind_some] at sig
  have run := ok.called
  rw [event] at run
  obtain ⟨⟨_,_,last⟩,call⟩ := run.visible
  rw [last] at sig
  have finish := ok.leaves
  rw [last,leave] at finish
  rw [←(Prod.mk.inj (Option.some.inj finish)).2]
  exact (child_invocation sig call).2

theorem known_finish (run : Finishes lib 59 post (some 25) mem)
    (ok : MachineCode.passed 59 post) :
    ∃ w, mem (.localSlot 27) = okValue 399 w ∧ post (.localSlot 0) = okValue 592 w := by
  obtain ⟨_,map,ret⟩ := run.step (pc := some 26) (fun _ => rfl)
  have result := transfer_step map (src := 27) (dst := 0) (fromTag := 399) (toTag := 592)
    (by decide +kernel) (by decide +kernel)
  rcases result with ⟨w,h,out⟩ | ⟨e,bad⟩
  · have last := ret.plain (pc := none) rfl (by rw [←overwrite out]; rfl)
    refine ⟨w,h,?_⟩
    rw [last.end_state,←overwrite out]
    rfl
  have last := ret.plain (pc := none) rfl (by rw [←overwrite bad]; rfl)
  have tag := ok rfl
  rw [last.end_state,←overwrite bad] at tag
  change some (1 : Nat) = some 0 at tag
  contradiction

theorem known_reply (frame : Frame lib fuel depth 59 x mem xs post ans y)
    (ok : MachineCode.passed 59 post)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup 59)
    (pc : p.number = 23) (event : p.event = some ev)
    (tail : Execution (handler lib fuel depth) lib.cleanup 59 post y p.next p.after p.stop ps) :
    ∃ w, ev.answer.value = okValue 399 w ∧ ans.value = okValue 592 (value pop w) := by
  have dest := child_receipt (k := 51) (d := 27) valid pc event (by decide +kernel)
  rw [next_block (pc := some 25) valid pc rfl] at tail
  obtain ⟨w,reply,out⟩ := known_finish ⟨_,_,_,_,_,tail⟩ ok
  refine ⟨w,dest.symm.trans reply,?_⟩
  have sent := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  rw [←HayateRustUllbcRelocate.back ans.value,←sent,out]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
