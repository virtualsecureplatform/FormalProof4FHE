module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrTop

@[expose] public section
/-! Recover coordinate and interpolation results from the two verifier imports. -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
theorem Resumes.coordinate
    (ran : Resumes machine i post stop (some j) mem start)
    (method : Records machine i j (quietRead tree.nextPoint))
    (sig : producer i j = some (d,1981)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [c₀,arg] keep) (fresh : d ∉ keep)
    (seen : borrowSlice (taken i j mem) arg = some pts) :
    ∃ mid m ys, SameSession start mid [] ∧ SavedSlots keep mem m ∧
      tree.coordinate c₀ pts = some ys ∧ m (.localSlot d) = .vector ys ∧
      Resumes machine i post stop pc m mid := by
  obtain ⟨_,_,v,live,got,same,rfl,tail⟩ := ran.read method sig next wire
  rw [TreeOperations.nextPoint,seen,Option.bind_eq_bind,Option.bind_some] at got
  obtain ⟨ys,result,h⟩ := Option.bind_eq_some_iff.mp got
  cases h
  exact ⟨_,_,_,same,live.write _ fresh,result,root_eq ..,tail⟩

theorem Resumes.interpolate
    (ran : Resumes machine i post stop (some j) mem start)
    (method : Records machine i j (quietRead tree.nextValues))
    (sig : producer i j = some (d,1982)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [endView ptr top,c₀] keep) (fresh : d ∉ keep)
    (row : OuterRead ptr (.vector top) mem) :
    ∃ mid m ws, SameSession start mid [] ∧ SavedSlots keep mem m ∧
      tree.interpolate top c₀ = some ws ∧ m (.localSlot d) = .vector ws ∧
      Resumes machine i post stop pc m mid := by
  obtain ⟨_,_,v,live,got,same,rfl,tail⟩ := ran.read method sig next wire
  rw [TreeOperations.nextValues,endView,vector_view (row.saved live).read,
    Option.bind_eq_bind,Option.bind_some] at got
  obtain ⟨ws,result,h⟩ := Option.bind_eq_some_iff.mp got
  cases h
  exact ⟨_,_,_,same,live.write _ fresh,result,root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
