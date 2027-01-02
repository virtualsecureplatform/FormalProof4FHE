module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafErrors

@[expose] public section
/-! Follow the accepted suffix through a finite execution of an arbitrary validation loop. -/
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

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

theorem Occurs.resume_at
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (ok : passed i post) (seen : Occurs ps j p) (top : i < count)
    (only : targetsAt i j (pointsInto [k]) = true) :
    AcceptsFrom lib i post k p.after := by
  obtain ⟨_,_,eq⟩ := List.mem_iff_append.mp seen.member
  obtain ⟨valid,tail⟩ := Loop.at_tail run eq
  have ret (finish : p.next = none) : passed i p.after := by
    rw [←(tail.end_state finish).1]
    exact ok
  rw [←seen.pc] at only
  have next := target_allowed valid top ret only
  cases pc : p.next with
  | none => rw [pc] at next; contradiction
  | some n =>
    rw [pc] at next tail
    have same : n = k := List.mem_singleton.mp (List.contains_iff_mem.mp next)
    subst n
    exact ⟨ok,_,_,_,_,_,tail⟩

def exitsTo (i dst : Nat) (pcs dead : List Nat) :=
  pcs.all fun j => targetsAt i j (fun n => pointsInto pcs n ||
    pointsInto [dst] n || pointsInto dead n)

theorem Rejections.interval
    (rej : Rejections lib i dead)
    (run : AcceptsFrom lib i post j mem)
    (active : j ∈ pcs) (shape : exitsTo i dst pcs dead = true)
    (safe : ∀ k ∈ pcs, ∀ m t, Transition lib i k m t → SavedSlots keep m t) :
    ∃ m, SavedSlots keep mem m ∧ AcceptsFrom lib i post dst m := by
  obtain ⟨x,y,f,g,trace,exec⟩ := run.resumes
  have ok := run.ok
  clear run
  generalize eq : (some j : Option Nat) = pc at exec
  have atStart : pointsInto pcs (nextPC pc) = true := by
    rw [←eq]
    exact List.contains_iff_mem.mpr active
  clear eq active
  induction exec with
  | done => contradiction
  | @cons p ps valid rest ih =>
    have here := List.contains_iff_mem.mp (show pcs.contains p.number = true from atStart)
    have ret (end₀ : p.next = none) : passed i p.after := by
      rw [←(rest.end_state end₀).1]
      exact ok
    have out := target_allowed valid rej.top ret (List.all_eq_true.mp shape _ here)
    have held := safe _ here _ _ ⟨_,_,_,valid,rfl,rfl,rfl⟩
    simp only [Bool.or_eq_true] at out
    rcases out with (more | goal) | fail
    · obtain ⟨_,live,done⟩ := ih more
      exact ⟨_,held.trans live,done⟩
    · cases step : p.next with
      | none => rw [step] at goal; contradiction
      | some k =>
        rw [step] at goal rest
        have same : k = dst := List.mem_singleton.mp (List.contains_iff_mem.mp goal)
        subst k
        exact ⟨_,held,ok,_,_,_,_,_,rest⟩
    exact (rej.never ⟨_,_,_,rest⟩ ok fail).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
