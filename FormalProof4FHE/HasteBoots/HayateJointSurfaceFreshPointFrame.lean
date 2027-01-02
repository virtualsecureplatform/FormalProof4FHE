module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointTrace

@[expose] public section
/-! Lift the loop invariant to the exported Rust value and the exact token interval of a matrixPoint frame. -/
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
open HayateRustUllbcRelocate (push pop value map_eq)
open HayateRustUllbcRelocate renaming address → migrate

def drawArgs (tr ptr : Addr) (len num width : Nat) : List Datum :=
  [.pointer tr none,.bits num,.bits width,.pointer ptr (some len)]

theorem bytes_fixed (label : Bytes) :
    value push (.array (encode label)) = .array (encode label) := by
  simp only [value,map_eq,encode,List.map_map]
  rfl

theorem point_enter (h : ptr.load mem = some (.array (encode label))) :
    PointArgs (enter 51 mem (drawArgs tr ptr label.length num width))
      (migrate push tr) (migrate push ptr) label num width := by
  refine ⟨rfl,rfl,rfl,rfl,Parents.outer_push ptr,?_⟩
  rw [(mirror 51 mem _).load,h,Option.map_some,bytes_fixed]

def PointReturned (compute : PairMethod) (label : Bytes) (num width : Nat)
    (ops : List Token) (v : Datum) :=
  ∃ vs, PointCoordinates compute label width num ops vs ∧ value push v = .vector vs

theorem PointMethods.returned_point (methods : PointMethods machine compute)
    (frame : Frame machine fuel depth 51 start mem (drawArgs tr ptr label.length num width)
      post ans stop)
    (h : ptr.load mem = some (.array (encode label))) (bound : num < 2^64)
    (success : ans.value = okValue 399 v) :
    SameSession start stop (issued (written start).closed.length start stop) ∧
    PointReturned compute label num width (issued (written start).closed.length start stop) v := by
  have current := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  rw [success] at current
  have ok : post (.localSlot 0) = okValue 399 (value push v) := current
  obtain ⟨_,_,begin₀,args,ran⟩ := methods.begin_loop (Frame.resumes frame) (point_enter h)
  obtain ⟨ops,vs,same,coords,eq⟩ := methods.point_suffix ran args (Nat.zero_le _) bound ok
  have sent : SameSession start stop ops := begin₀.join same
  rw [sent.emits.read]
  exact ⟨sent,vs,coords,eq⟩

theorem PointReturned.exported (h : PointReturned compute label num width ops v) :
    ∃ vs, PointCoordinates compute label width num ops vs ∧ v = .vector (vs.map (value pop)) := by
  obtain ⟨vs,coords,eq⟩ := h
  refine ⟨vs,coords,?_⟩
  rw [←HayateRustUllbcRelocate.back v,eq,value,map_eq]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
