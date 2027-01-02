module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackLayout

@[expose] public section
/-! Protect a borrowed proof and the five split operands across the nested stacked verifier call. -/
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
set_option maxRecDepth 135000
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {depth₀ gates : Nat}
open Parents (Existing)
variable {gates₀ : List Datum} {labels : List Nat} {cl : Datum}
variable {sourcePC destPC d₀ : Nat}
def splitKeep (b : Bool) := rowSlot (stackFrame b) :: splitSlots b

theorem InnerCall.external_writer (call : InnerCall lib i j k d mem after x y ev inner)
    (writes : paths k = [.arg 0])
    (receiver : ev.request.values[0]? = some (txCell tx)) (free : tx ≠ ℓ)
    (ref : atRow slot ℓ mem) (live : slot ∈ keep)
    (saved : SavedSlots keep mem ev.taken) (fresh : d ∉ keep) :
    RowKept keep ℓ mem after := by
  obtain ⟨_,_,frame⟩ := call.frame
  have kept : RowKept keep ℓ mem ev.taken := row_kept saved
  have active := kept.address live ref
  have stable : RowKept keep ℓ ev.taken ev.written := by
    apply row_effects call.changed active
    apply row_loans (reply_iff.mp frame.returned).2 active
    intro p h
    rw [writes] at h
    cases List.mem_singleton.mp h
    simp [rowLoan,HayateRustUllbcEffects.follow,receiver,txCell,Datum.present,Datum.target,
      staysOff,base,rowTarget,Ne.symm free]
  refine (kept.trans stable).trans ?_
  rw [call.placed]
  intro r ok
  apply away
  rintro rfl
  exact fresh (List.contains_iff_mem.mp ok)

theorem RowLive.stack_return
    (live : RowLive (stackFrame b) ℓ tx origin)
    (storage : RowStorage lib)
    (prior : Before lib (stackFrame b) (stackPC b 122) origin mem)
    (call : InnerCall lib (stackFrame b) (stackPC b 122) 22 (stackReg b 176)
      mem after x y ev inner) :
    RowKept (splitKeep b) ℓ mem after := by
  have late : stackPC b 122 = rowEnd (stackFrame b) := by cases b <;> rfl
  rw [late] at prior call
  obtain ⟨_,prep⟩ := call.prepared
  have same := storage.forwarded live (by cases b <;> decide) prior prep.ops
  have held := storage.reached live (by cases b <;> decide) prior
  apply call.external_writer rfl _ live.separate (live.kept held).proof List.mem_cons_self
    (prep.saved _ (by cases b <;> rfl)) (by cases b <;> decide)
  exact (prep.moved 0 _ (by cases b <;> rfl)).trans (congrArg some same)

theorem SplitParams.relay (input : SplitParams b k mem)
    (jobs : JobMethods lib make (jobSite b .batch)) (clean : lib.cleanup = Parents.discard)
    (path : Walk lib (stackFrame b) [stackPC b 110,stackPC b 116] mem after) :
    SplitParams b k after := by
  obtain ⟨_,first,last⟩ := path.uncons
  have rows : ReadOnlyAt lib (stackFrame b) (stackPC b 110) derefVec := by
    cases b <;> exact jobs.rows
  have forms : ReadOnlyAt lib (stackFrame b) (stackPC b 116) derefVec := by
    cases b <;> exact jobs.forms
  have left := unchanged_import first clean (rows.imports (keep := splitSlots b))
    (by cases b <;> rfl)
  have right := unchanged_import last.single clean (forms.imports (keep := splitSlots b))
    (by cases b <;> rfl)
  exact input.kept fun _ h => (left.trans right).slot_eq h

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
