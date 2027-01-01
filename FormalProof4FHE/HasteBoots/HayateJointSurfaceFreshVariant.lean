module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankReturn

@[expose] public section
/-! Recover the input of a successful Result branch or error map. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
/-- Error mapping and the question mark operator preserve a successful payload.
In the other direction, a successful destination requires exactly that payload. -/
def Transfers (fromTag toTag : Nat) (input out : Datum) :=
  (∃ v, input = .data fromTag (some 0) [v] ∧ out = .data toTag (some 0) [v]) ∨
    ∃ e, out = .data toTag (some 1) [e]

theorem Transfers.trans {midTag : Nat} (first : Transfers fromTag midTag input raw)
    (last : Transfers midTag toTag raw out) : Transfers fromTag toTag input out := by
  rcases last with ⟨v,rfl,out⟩ | failed
  · rcases first with ⟨w,src,same⟩ | ⟨e,bad⟩
    · cases same
      exact .inl ⟨_,src,out⟩
    cases bad
  exact .inr failed

def transferredTags : ResultOp → Option (Nat × Nat)
  | .branch i j _ | .mapErr i j => some (i,j)
  | _ => none

theorem transfer_ok {payload : HayateRustUllbcResult.Payload}
    (tags : transferredTags op = some (fromTag,toTag))
    (ran : Results.evaluate payload id op mem (input :: xs) = some out) :
    Transfers fromTag toTag input out := by
  rw [Results.evaluate] at ran
  obtain ⟨r,decoded,got⟩ := Option.bind_eq_some_iff.mp ran
  cases r with
  | ok v =>
    have success : input = .data (Results.receiver op) (some 0) [v] := by
      unfold Results.unpack at decoded
      split at decoded
      · split at decoded
        · rename_i h
          obtain ⟨_,read,eq⟩ := Option.map_eq_some_iff.mp decoded
          cases eq
          rw [h.1,HayateRustUllbcBranchReads.present read]
        contradiction
      · split at decoded <;> try contradiction
        obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp decoded
        contradiction
      contradiction
    cases op <;> try contradiction
    all_goals cases Option.some.inj tags
    · cases xs <;> try contradiction
      exact .inl ⟨_,success,(Option.some.inj got).symm⟩
    cases xs with
    | nil => contradiction
    | cons c rest =>
      cases rest <;> try contradiction
      exact .inl ⟨_,success,(Option.some.inj got).symm⟩
  | error e =>
    cases op <;> try contradiction
    all_goals cases Option.some.inj tags
    · cases xs <;> try contradiction
      cases got
      exact .inr ⟨_,rfl⟩
    cases xs with
    | nil => contradiction
    | cons c rest =>
      cases rest <;> try contradiction
      change ((payload id mem (some c) e).bind Datum.present).bind
        (fun er => some (Datum.data toTag (some 1) [er])) = some out at got
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp got
      exact .inr ⟨_,(Option.some.inj eq).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
