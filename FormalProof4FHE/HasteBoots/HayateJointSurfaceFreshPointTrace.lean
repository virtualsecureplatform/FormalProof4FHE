module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointAdvance

@[expose] public section
/-! Every returned point coordinate comes from one logged, width-checked challenge and one successful pair computation. -/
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
/-- Coordinates in the order returned by the Rust loop. The word lists are
the field tokens in the same invocation's transcript, in that same order. -/
inductive PointCoordinates (compute : PairMethod) (label : Bytes) (width : Nat) :
    Nat → List Token → List Datum → Prop
  | nil : PointCoordinates compute label width 0 [] []
  | cons {n ns ops z vals} (size : List.length ns = width) (bound : width ≤ 548)
      (pair : compute (primeCells ns) = some (.ok z))
      (rest : PointCoordinates compute label width n ops vals) :
      PointCoordinates compute label width (n+1) (Feedback.prime label width ns ++ ops)
        (matrixPair z :: vals)

theorem PointCoordinates.length (trace : PointCoordinates compute label width n ops vals) :
    vals.length = n ∧ ops.length = n * 3 := by
  induction trace with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ ih =>
    constructor
    · rw [List.length_cons,ih.1]
    rw [List.length_append,ih.2,Nat.succ_mul,Nat.add_comm]
    rfl

theorem PointMethods.point_suffix (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 3) mem start)
    (args : PointLoop mem tr ptr label num width idx vals) (le : idx ≤ num)
    (bound : num < 2^64) (ok : post (.localSlot 0) = okValue 399 v) :
    ∃ ops tail, SameSession start stop ops ∧
      PointCoordinates compute label width (num-idx) ops tail ∧ v = .vector (vals ++ tail) := by
  induction dist : num-idx using Nat.strong_induction_on generalizing idx start mem vals with
  | ind n ih =>
    obtain ⟨m,args₁,step⟩ := args.compare ran le bound
    by_cases lt : idx < num
    · rw [ite_eq_left lt] at step
      obtain ⟨_,_,ns,z,draw,len,small,applied,args₂,coins,ref,value,tail⟩ :=
        methods.passed step args₁ ok
      obtain ⟨_,_,silent,args₃,read,rest⟩ := methods.push_pair tail args₂ ref value
      obtain ⟨_,args₄,more⟩ := methods.advance_point rest args₃ (read.trans coins) (by omega)
      obtain ⟨ops,vs,emit,trace,out⟩ := ih (num-(idx+1)) (by omega) more args₄ (by omega) rfl
      rw [show n = num-(idx+1)+1 by omega]
      rw [List.append_assoc,List.singleton_append] at out
      exact ⟨_,_,(draw.silent silent).join emit,.cons len small applied trace,out⟩
    rw [ite_eq_right lt] at step
    obtain ⟨result,rfl⟩ := args₁.finish_point step
    rw [result] at ok
    rw [show n = 0 by omega]
    refine ⟨[],[],.idle _,.nil,?_⟩
    simp only [okValue,Datum.data.injEq,List.cons.injEq,true_and,and_true] at ok
    rw [List.append_nil,ok]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
