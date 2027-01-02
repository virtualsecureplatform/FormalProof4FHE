module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointBranch

@[expose] public section
/-! A failed matrix pair propagates through both drops and cannot yield a successful point. -/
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
theorem PointMethods.failed (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 16) mem start)
    (value : mem (.localSlot 18) = pointControl (.error ()))
    (words : mem (.localSlot 11) = .vector (primeCells ns))
    (accum : mem (.localSlot 5) = .vector vals) : post (.localSlot 0) = pointError := by
  obtain ⟨m,kept,error₀,tail₀⟩ := point_residual ran value
  have coins := (kept.slot_eq (by decide)).trans words
  obtain ⟨m₁,left,tail₁⟩ := tail₀.local_step (pc := some 24) (test := SavedSlots [0,5] m) (by
    intro _ _
    rw [singleStep,methods.drop,←overwrite coins]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  have vec := (left.slot_eq (by decide)).trans ((kept.slot_eq (by decide)).trans accum)
  obtain ⟨m₂,right,tail₂⟩ := tail₁.local_step (pc := some 25) (test := SavedSlots [0] m₁) (by
    intro _ _
    rw [singleStep,methods.drop,←overwrite vec]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  have result := (right.slot_eq (by decide)).trans ((left.slot_eq (by decide)).trans error₀)
  obtain ⟨_,eq,tail₃⟩ := tail₂.local_step (pc := none) (test := fun m => m (.localSlot 0) = pointError)
    (by intro _ _; rw [←overwrite result]; exact ⟨_,rfl,rfl⟩)
  rw [tail₃.done.1]
  exact eq

theorem PointMethods.passed (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 4) mem start)
    (args : PointLoop mem tr ptr label num width idx vals)
    (ok : post (.localSlot 0) = okValue 399 v) :
    ∃ mid m ns z, SameSession start mid (Feedback.prime label width ns) ∧
      ns.length = width ∧ width ≤ 548 ∧ compute (primeCells ns) = some (.ok z) ∧
      PointLoop m tr ptr label num width idx vals ∧
      m (.localSlot 11) = .vector (primeCells ns) ∧ m (.localSlot 16) = Parents.localPointer 5 ∧
      m (.localSlot 18) = pointControl (.ok z) ∧ Resumes machine 51 post stop (some 15) m mid := by
  obtain ⟨mid,_,ns,pair,em,len,bound,applied,loop₁,coins,ref,value,tail⟩ :=
    methods.coordinate ran args
  obtain ⟨_,kept,branch,rest⟩ := point_branch tail value
  have args' := loop₁.kept (kept.thin (by simp [beforePush]))
  have words := (kept.slot_eq (by decide)).trans coins
  cases pair with
  | ok z => exact ⟨_,_,_,_,em,len,bound,applied,args',words,
      (kept.slot_eq (by decide)).trans ref,branch,rest⟩
  | error e =>
    cases e
    rw [methods.failed rest branch words args'.accum] at ok
    simp [pointError,okValue] at ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
