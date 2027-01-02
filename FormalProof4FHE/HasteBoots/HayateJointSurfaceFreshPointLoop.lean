module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointResume

@[expose] public section
/-! Carry the exact point accumulator, loop counter, transcript reference and label through the Rust draw loop. -/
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
structure PointArgs (mem : Heap) (tr ptr : Addr) (label : Bytes) (num width : Nat) : Prop where
  transcript : mem (.localSlot 1) = .pointer tr none
  bound : mem (.localSlot 2) = .bits num
  size : mem (.localSlot 3) = .bits width
  name : mem (.localSlot 4) = .pointer ptr (some label.length)
  external : OuterRef ptr
  bytes : ptr.load mem = some (.array (encode label))

def pointSlots := [1,2,3,4,5,7]

structure PointLoop (mem : Heap) (tr ptr : Addr) (label : Bytes) (num width idx : Nat)
    (vals : List Datum) : Prop extends PointArgs mem tr ptr label num width where
  accum : mem (.localSlot 5) = .vector vals
  index : mem (.localSlot 7) = .bits idx

theorem PointArgs.kept (args : PointArgs mem tr ptr label num width)
    (kept : SavedSlots [1,2,3,4] mem after) :
    PointArgs after tr ptr label num width :=
  ⟨(kept.slot_eq (by decide)).trans args.transcript,(kept.slot_eq (by decide)).trans args.bound,
    (kept.slot_eq (by decide)).trans args.size,(kept.slot_eq (by decide)).trans args.name,
    args.external,(kept.load args.external).trans args.bytes⟩

theorem PointLoop.kept (loop₀ : PointLoop mem tr ptr label num width idx vals)
    (kept : SavedSlots pointSlots mem after) : PointLoop after tr ptr label num width idx vals :=
  ⟨loop₀.toPointArgs.kept (kept.thin (by simp [pointSlots])),
    (kept.slot_eq (by decide)).trans loop₀.accum,(kept.slot_eq (by decide)).trans loop₀.index⟩

theorem PointMethods.begin_loop (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 0) mem start)
    (args : PointArgs mem tr ptr label num width) :
    ∃ mid m, SameSession start mid [] ∧ PointLoop m tr ptr label num width 0 [] ∧
      Resumes machine 51 post stop (some 3) m mid := by
  have wire : Wired 51 0 mem [.bits num] [1,2,3,4] := by
    rw [←overwrite args.bound]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  obtain ⟨mid,m,v,saved,eq,same,_,tail⟩ :=
    ran.read (d := 5) (fn := 602) (pc := some 2) methods.empty rfl (fun _ => rfl) wire
  have value : Datum.vector [] = v := Option.some.inj eq
  subst v
  refine ⟨mid,?_⟩
  suffices ∃ m, PointLoop m tr ptr label num width 0 [] ∧
      Resumes machine 51 post stop (some 3) m mid by
    obtain ⟨m,loop₀,rest⟩ := this
    exact ⟨m,same,loop₀,rest⟩
  apply tail.local_step
  intro _ _
  refine ⟨_,rfl,?_,rfl,rfl⟩
  exact (args.kept saved).kept ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
