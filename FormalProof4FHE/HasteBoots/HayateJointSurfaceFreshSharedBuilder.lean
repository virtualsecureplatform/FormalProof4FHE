module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedContext

@[expose] public section
/-! Use the live profile to form the Rust shape with sixteen rotation factors or thirteen switching factors. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}

abbrev ProductBuilder := Nat → Nat → Nat → Option Datum

def productCall (build : ProductBuilder) : PureFn := fun _ xs =>
  match xs with
  | [.bits n,.bits w,.bits d] => build n w d
  | _ => none

structure ProductMethods (lib : Imports S) (fs : FoldSite) (build : ProductBuilder) : Prop where
  weights : ReadOnlyAt lib fs.parent fs.size vecLen
  checks : ReadOnlyAt lib fs.parent fs.checks vecLen
  vars : ReadOnlyAt lib fs.parent fs.vars (profileReader 0)
  shape : ReadOnlyAt lib fs.parent fs.build (productCall build)
  view : ReadOnlyAt lib fs.parent fs.view derefVec

theorem FoldContext.var_read (args : FoldContext fs api ptr ℓ id num width z weights mem)
    (calls : ProductMethods lib fs build₀) (step : Transition lib fs.parent fs.vars mem after) :
    FoldContext fs api ptr ℓ id num width z weights after ∧
      after (.localSlot fs.varsSlot) = .bits num := by
  have wire : Wired fs.parent fs.vars mem [rolePointer ptr fs.profile] fs.live := by
    rw [←overwrite args.profile.arg,←allocated_value args.profile.cell]
    cases fs <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,_,save⟩ := calls.vars.read_result (d := fs.varsSlot) (fn := 109) step
    (by cases fs <;> rfl) wire (by cases fs <;> decide)
  have actual := (wire.saved.load (a₀ := geometryWord (profileRole ptr fs.profile) 0)
    args.profile.outer).trans args.profile.vars
  exact ⟨args.kept save,Option.some.inj (read.symm.trans actual)⟩

theorem FoldContext.construct (args : FoldContext fs api ptr ℓ id num width z weights mem)
    (calls : ProductMethods lib fs build₀) (vars : mem (.localSlot fs.varsSlot) = .bits num)
    (step : Transition lib fs.parent fs.build mem after) :
    FoldContext fs api ptr ℓ id num width z weights after ∧
      build₀ num width fs.arity = some (after (.localSlot fs.shapeSlot)) := by
  have wire : Wired fs.parent fs.build mem [.bits num,.bits width,.bits fs.arity] fs.live := by
    rw [←overwrite vars,←overwrite args.columns,←overwrite args.digits]
    cases fs <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,_,save⟩ := calls.shape.read_result (d := fs.shapeSlot)
    (fn := if fs.main then 110 else 965) step (by cases fs <;> rfl)
    wire (by cases fs <;> decide)
  exact ⟨args.kept save,read⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
