module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchIndex

@[expose] public section
/-! Pass the exact indexed table to virtual_public_input_query and recover its result at the callback boundary. -/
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
theorem CallbackLoans.sent (loans : CallbackLoans pin mem ptr num width n)
    (prep : PreparedAt 78 2 mem m ev)
    (size : ev.request.values.length = (sourceBody 59).arity) :
    let child := enter 59 ev.taken ev.request.values
    KnownArgs child (migrate push (.root (.allocation (callbackTx pin))))
      (migrate push (migrate push ptr)) num width ∧
    child (.localSlot 3) = .pointer (migrate push (callbackElement n)) none := by
  have keep := prep.ops.kept (keep := [6,7]) (by decide +kernel)
  have tx := prep.argument (n := 0) (d := 6) size rfl
  have pp := prep.argument (n := 1) (d := 7) size rfl
  have table := prep.argument (n := 2) (d := 8) size rfl
  have target : m (.localSlot 8) = .pointer (callbackElement n) none := by
    apply prep.ops.extract (lo := 2) (len := 2) loans.table (by decide +kernel)
    intro _ eq
    rw [←overwrite eq]
    rfl
  have copy := loans.profile.enter (k := 59) (after := enter 59 ev.taken ev.request.values)
    ⟨_,_,prep.saved [] (by decide +kernel),rfl⟩
  exact ⟨⟨tx.trans (congrArg (value push) ((keep.slot_eq (by decide)).trans loans.tx)),
    pp.trans (congrArg (value push) ((keep.slot_eq (by decide)).trans loans.ref)),
    copy.outer,copy.vars,copy.columns⟩,table.trans (congrArg (value push) target)⟩

theorem callback_answer
    (frame : Frame lib fuel depth 78 x mem xs post ans y)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup 78)
    (pc : p.number = 2) (event : p.event = some ev)
    (tail : Execution (handler lib fuel depth) lib.cleanup 78 post y p.next p.after p.stop ps)
    (trace : PointReturned compute knownChallenge num width ops (.vector vals))
    (stable : FixedPairs compute)
    (sent : ev.answer.value = okValue 592 (.vector vals)) :
    ans.value = okValue 592 (.vector vals) := by
  have ret := (child_receipt (k := 59) (d := 0) valid pc event (by decide +kernel)).trans sent
  rw [next_block (pc := some 4) valid pc rfl] at tail
  have last : Finishes lib 78 post (some 4) p.after := ⟨_,_,_,_,_,tail⟩
  have done := last.plain (pc := none) rfl (by rw [←overwrite ret]; rfl)
  have out : post (.localSlot 0) = okValue 592 (.vector vals) := by
    rw [done.end_state,←overwrite ret]
    rfl
  have exported := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  rw [←HayateRustUllbcRelocate.back ans.value,←exported,out]
  change okValue 592 (value pop (.vector vals)) = _
  rw [trace.fixed stable]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
