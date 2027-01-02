module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchTuple

@[expose] public section
/-! Replay the Vec index and the reborrowed transcript, public profile and selected table arguments of the callback. -/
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
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open Loop.Wiring (front)

def callbackTable := migrate push tableRef
def callbackElement (n : Nat) := Addr.element callbackTable n

theorem ReadOnlyAt.read_result (installed : ReadOnlyAt lib i j f)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : Wired i j mem xs keep) (fresh : d ∉ keep) :
    f (taken i j mem) xs = some (after (.localSlot d)) ∧
    after = replace (taken i j mem) (.localSlot d) (after (.localSlot d)) ∧
    SavedSlots keep mem after := by
  obtain ⟨_,_,_,valid,num,rfl,rfl⟩ := tr
  obtain ⟨ev,call,put⟩ := read_only_call installed valid num pc
  obtain ⟨args,heap⟩ := receipt_front valid num call.event wire.args_eq
  have ret := call.value
  rw [args,heap,←call.stored] at ret
  rw [heap,←call.stored] at put
  exact ⟨ret,put,put.symm ▸ wire.saved.write _ fresh⟩

structure CallbackLoans (pin : Nat) (mem : Heap) (ptr : Addr) (num width n : Nat) : Prop where
  tx : mem (.localSlot 6) = allocated (callbackTx pin)
  ref : mem (.localSlot 7) = .pointer (migrate push ptr) none
  table : mem (.localSlot 10) = .pointer (callbackElement n) none
  profile : QueryProfile mem (migrate push ptr) num width

set_option maxRecDepth 132000 in
set_option maxHeartbeats 16000000 in
theorem QueryMethods.indexed (methods : QueryMethods machine compute)
    (args : CallbackInput pin origin ptr num width n)
    (prior : Before machine 78 2 origin mem) :
    CallbackLoans pin mem ptr num width n := by
  have cert : Loop.Wiring.Prelude.certified 78 (workerPrior 78) = true := by decide +kernel
  have tr₀ := (prior.walk (pcs := [0]) cert (by decide) rfl).single
  have wire : Wired 78 0 origin [.pointer callbackTable none,.bits n] [] := by
    rw [←overwrite args.recv,←allocated_value args.cap,←overwrite args.args]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,put,kept⟩ := methods.index.read_result (d := 10) (fn := 2392)
    tr₀ (by decide +kernel) wire (by simp)
  have indexed : mem (.localSlot 10) = .pointer (callbackElement n) none := by
    simp only [vecIndex,Loop.StdLib.index,Option.bind_eq_bind] at read
    obtain ⟨_,hit,out⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp hit
    split at step <;> try contradiction
    split at step <;> cases step
    exact out.symm
  refine ⟨?_,?_,indexed,args.profile.kept kept⟩
  all_goals
    rw [put,←overwrite args.recv,←allocated_value args.cap,←overwrite args.args]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
