module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchAdvance

@[expose] public section
/-! Prove the ordered vector result along every successful ULLBC visitor execution. -/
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
theorem QueryQueue.at_callback (st : QueryQueue (some 4) mem todo target) :
    ∃ acc, mem (.localSlot 5) = .vector acc ∧ target = acc ++ todo.map Datum.vector := by
  cases st with
  | buffer _ cell goal => exact ⟨_,cell,goal⟩
  | ready here _ _ _ _ => simp at here
  | _ => contradiction

theorem QueryQueue.collect {g : Visitor} (methods : RowMethods machine g)
    (std : ReadOnly machine) (safe : Storage machine)
    (run : Execution (handler machine fuel depth) machine.cleanup g.method post stop pc mem start path)
    (ret : passed g.method post)
    (status : g.Status total (Visitor.keyCell pin) [] pc mem n)
    (replies : queryReplies path = todo.map queryRowReply)
    (st : QueryQueue pc mem todo target) :
    post (.localSlot 0) = okValue 646 (.vector target) := by
  induction run generalizing n todo with
  | done =>
    have finish : todo = [] := by simpa [queryReplies,Visitor.turns] using replies.symm
    subst todo
    exact st.at_exit
  | @cons p ps valid rest ih =>
    have returns (last : p.next = none) : passed g.method p.after := by
      rw [←(rest.end_state last).1]
      exact ret
    have advance := status.advance safe valid returns
    by_cases site : p.number = 4
    · have split : queryReplies (p::ps) = p.after (.localSlot 15) :: queryReplies ps := by
        simp [queryReplies,Visitor.turns,site]
      rw [split] at replies
      cases todo with
      | nil => contradiction
      | cons vs todo =>
        obtain ⟨reply,tail⟩ := List.cons.inj replies
        rw [site] at status st
        obtain ⟨acc,cell,goal⟩ := st.at_callback
        obtain ⟨saved,ptr⟩ := after_query_call methods.vector safe valid site status.entering.1
        have next := Visitor.edge (g := g) valid returns
        rw [site] at next
        exact ih advance tail (.waiting (List.mem_singleton.mp next) (saved.trans cell) ptr reply goal)
    have split : queryReplies (p::ps) = queryReplies ps := by simp [queryReplies,Visitor.turns,site]
    rw [split] at replies
    exact ih advance replies (st.non_callback methods std valid returns site)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
