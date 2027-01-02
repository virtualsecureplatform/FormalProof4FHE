module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointPush

@[expose] public section
/-! Prove the wrapping counter increment stays in range and recover the vector at the normal return. -/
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
theorem PointMethods.advance_point (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 21) mem start)
    (args : PointLoop mem tr ptr label num width idx vals)
    (coins : mem (.localSlot 11) = .vector (primeCells ns))
    (size : idx + 1 < 2^64) :
    ∃ m, PointLoop m tr ptr label num width (idx+1) vals ∧
      Resumes machine 51 post stop (some 3) m start := by
  obtain ⟨m,⟨kept,next⟩,tail⟩ := ran.local_step (pc := some 23)
    (test := fun m => SavedSlots [1,2,3,4,5] mem m ∧ m (.localSlot 7) = .bits (idx+1)) (by
      intro _ _
      rw [singleStep,methods.drop,←overwrite coins,←overwrite args.index,←Visitor.bump_eq size]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  have args' : PointLoop m tr ptr label num width (idx+1) vals :=
    ⟨args.toPointArgs.kept (kept.thin (by simp)),(kept.slot_eq (by decide)).trans args.accum,next⟩
  apply tail.local_step
  intro _ _
  exact ⟨_,rfl,args'.kept ⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩

theorem PointLoop.finish_point (args : PointLoop mem tr ptr label num width idx vals)
    (ran : Resumes machine 51 post stop (some 5) mem start) :
    post (.localSlot 0) = okValue 399 (.vector vals) ∧ stop = start := by
  obtain ⟨_,out,tail⟩ := ran.local_step (pc := none)
    (test := fun m => m (.localSlot 0) = okValue 399 (.vector vals)) (by
      intro _ _
      rw [←overwrite args.accum]
      exact ⟨_,rfl,rfl⟩)
  rw [tail.done.1,tail.done.2]
  exact ⟨out,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
