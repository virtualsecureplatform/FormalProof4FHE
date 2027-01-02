module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRecord

@[expose] public section
/-! Read a scalar challenge at the label borrowed from the current frame. -/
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
theorem Resumes.coin
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j coinRecord)
    (sig : producer i j = some (d,fn)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [arg,labelArg slot label] keep)
    (name : (Addr.root (.localSlot slot)).load (taken i j mem) = some (.array (encode label))) :
    ∃ mid ns, SameSession start mid (Feedback.coin label ns) ∧
      Resumes machine i post stop pc (replace (taken i j mem) (.localSlot d)
        (drawnCell ns)) mid := by
  obtain ⟨mid,_,q,_,_,out,_,sent,⟨lab,ns,read,rfl,rfl⟩,effects,issued,closed,
    rfl,rest⟩ := ran.record record sig next wire
  have labEq : message (taken i j mem) (.root (.localSlot slot)) label.length = some label := by
    generalize (Addr.root (.localSlot slot)) = dest at name ⊢
    apply HayateRustUllbcHashState.message_iff.mpr
    simp [Addr.load,name,Datum.elements,encode]
  rw [sent,labelArg,coinArgs,labEq] at read
  cases read
  have eq := Option.some.inj (show some (taken i j mem) = some out from effects)
  subst out
  exact ⟨mid,ns,⟨issued,closed⟩,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
