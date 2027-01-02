module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointPair

@[expose] public section
/-! Compute both ControlFlow variants and the exact result propagated on a failed coordinate. -/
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
variable {z : Datum × Datum} {pair : Except Unit (Datum × Datum)}

def pointControl : Except Unit (Datum × Datum) → Datum
  | .ok z => .data 661 (some 0) [matrixPair z]
  | .error _ => .data 661 (some 1) [.data 634 (some 1) [.tuple []]]

def branchPC : Except Unit (Datum × Datum) → Nat
  | .ok _ => 15
  | .error _ => 16

def beforePush := 11 :: 16 :: pointSlots

theorem point_branch (ran : Resumes machine 51 post stop (some 13) mem start)
    (value : mem (.localSlot 19) = pairResult pair) :
    ∃ m, SavedSlots beforePush mem m ∧ m (.localSlot 18) = pointControl pair ∧
      Resumes machine 51 post stop (some (branchPC pair)) m start := by
  obtain ⟨m,⟨kept,eq⟩,tail⟩ := ran.local_step (pc := some 14)
    (test := fun m => SavedSlots beforePush mem m ∧ m (.localSlot 18) = pointControl pair) (by
      intro _ _
      rw [←overwrite value]
      cases pair <;> exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m',kept',rest⟩ := tail.local_step (pc := some (branchPC pair))
    (test := SavedSlots (18 :: beforePush) m) (by
      intro _ _
      rw [←overwrite eq]
      cases pair <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,kept.trans (kept'.thin (by simp)),(kept'.slot_eq List.mem_cons_self).trans eq,rest⟩

def pointError := Datum.data 399 (some 1) [.tuple []]

def evacuated (tag : Nat) := Datum.data 661 (some tag) [.vacant]

theorem point_residual (ran : Resumes machine 51 post stop (some 16) mem start)
    (value : mem (.localSlot 18) = pointControl (.error ())) :
    ∃ m, SavedSlots [5,11] mem m ∧ m (.localSlot 0) = pointError ∧
      Resumes machine 51 post stop (some 22) m start := by
  obtain ⟨m,⟨kept,eq,moved⟩,tail⟩ := ran.local_step (pc := some 20)
    (test := fun m => SavedSlots [5,11] mem m ∧ m (.localSlot 0) = pointError ∧
      m (.localSlot 18) = evacuated 1) (by
      intro _ _
      rw [←overwrite value]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩)
  obtain ⟨_,saved,rest⟩ := tail.local_step (pc := some 22)
    (test := SavedSlots [0,5,11] m) (by
      intro _ _
      rw [←overwrite moved]
      exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,kept.trans (saved.thin (by simp)),(saved.slot_eq List.mem_cons_self).trans eq,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
