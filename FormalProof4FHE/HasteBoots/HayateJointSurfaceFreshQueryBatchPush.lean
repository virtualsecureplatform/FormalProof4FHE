module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchControl

@[expose] public section
/-! Follow the visitor’s borrow across the callback and apply the actual Vec::push update. -/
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
variable {acc target : List Datum} {todo : List (List Datum)} {vs : List Datum}
    {step : Passage (State α T)} {path : List (Passage (State α T))}
variable {g : Visitor}

theorem RowMethods.push_query (methods : RowMethods machine g)
    (tr : Transition machine g.method 11 mem after)
    (cell : mem (.localSlot 5) = .vector acc)
    (ptr : mem (.localSlot 12) = visitorCursor)
    (control : mem (.localSlot 14) = queryControl vs) :
    after (.localSlot 5) = .vector (acc ++ [.vector vs]) := by
  have wire : Wired g.method 11 mem [visitorCursor,.vector vs] [5] := by
    rw [←overwrite ptr,←overwrite control]
    have vector := methods.vector
    cases g <;> first | contradiction | exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := tr
  have sig : producer g.method 11 = some (11,495) := by
      have vector := methods.vector
      cases g <;> first | contradiction | rfl
  obtain ⟨ev,event,_,sent,placed,_⟩ := Loop.produced sig valid num
  obtain ⟨args,saved⟩ := wire.live valid num event
  have called := valid.called
  rw [event] at called
  obtain ⟨_,call⟩ := called.visible
  obtain ⟨_,⟨read,_⟩,_⟩ := methods.push _ _ _ _ _ sent
  have current := (saved.slot_eq List.mem_cons_self).trans cell
  rw [args,visitorCursor,pushQueries,pushSources,Addr.load,current] at read
  have result : (⟨.tuple [],[.update (.arg 0) (.vector (acc ++ [.vector vs]))]⟩ : Reply) =
      ev.answer := Option.some.inj read
  have changed := call.changed
  rw [←result,args] at changed
  have wrote : replace ev.taken (.localSlot 5) (.vector (acc ++ [.vector vs])) = ev.written :=
    Option.some.inj changed
  rw [placed,←wrote]
  rfl

theorem after_query_call (vector : g ≠ .rotation) (safe : Storage lib)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (site : p.number = 4) (ready : g.Loaded total (Visitor.keyCell pin) [] p.mem) :
    p.after (.localSlot 5) = p.mem (.localSlot 5) ∧ p.after (.localSlot 12) = visitorCursor := by
  obtain ⟨ev,event,_⟩ := Visitor.reported (g := g) valid site ()
  obtain ⟨_,before,ref,_,kept⟩ := visitor_callback vector safe valid site event ready
  exact ⟨(kept.slot_eq (by decide)).trans (before.slot_eq (by decide)),
    (kept.slot_eq (by decide)).trans ref⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
