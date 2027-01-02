module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobInstall

@[expose] public section
/-! Certify error-only regions, including explicit Err construction, residual conversion and shared cleanup. -/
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

def pointsInto (sites : List Nat) : Nat → Bool
  | 0 => false
  | j+1 => sites.contains j

def errorRegion (i : Nat) (dead cleanup marks₀ : List Nat) :=
  dead.all fun j =>
    targetsAt i j (pointsInto dead) ||
    ((marks₀.contains j || residualBlock i j) && targetsAt i j (cleanupDest cleanup))

structure Rejections (lib : Imports S) (i : Nat) (dead : List Nat) : Prop where
  top : i < count
  never : ∀ {post pc mem x y}, Resumes lib i post y pc mem x → passed i post →
    pointsInto dead (nextPC pc) = true → False

theorem rejected_region
    (clean : lib.cleanup = Parents.discard) (top : i < count)
    (check : MachineCode.checked i = true) (code : cleanupCode i cleanup = true)
    (shape : errorRegion i dead cleanup marks₀ = true)
    (marked : ∀ j ∈ marks₀, ∀ m t, Transition lib i j m t →
      tagOrBits (t (.localSlot 0)) = some 1) :
    Rejections lib i dead := by
  refine ⟨top,?_⟩
  intro post pc mem x y resume ok hit
  obtain ⟨gas,stack,path,run⟩ := resume
  induction run with
  | done => contradiction
  | @cons p ps valid rest ih =>
    have ret (end₀ : p.next = none) : passed i p.after := by
      rw [←(rest.end_state end₀).1]
      exact ok
    have active := List.contains_iff_mem.mp (show dead.contains p.number = true from hit)
    have route := List.all_eq_true.mp shape _ active
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at route
    rcases route with normal | ⟨error,target⟩
    · exact ih (target_allowed valid top ret normal)
    apply no_failed_cleanup rest clean top ok check code (target_allowed valid top ret target)
    have step : Transition lib i p.number p.mem p.after := ⟨_,_,_,valid,rfl,rfl,rfl⟩
    rcases error with label | residual
    · exact marked _ label _ _ step
    exact residual_step step residual

structure AcceptsFrom (lib : Imports S) (i : Nat) (post : Heap) (j : Nat) (m : Heap) : Prop where
  ok : passed i post
  resumes : ∃ x y, Resumes lib i post y (some j) m x

theorem Rejections.next
    (rej : Rejections lib i dead) (run : AcceptsFrom lib i post j mem)
    (path : targetsAt i j (fun n => pointsInto pcs n || pointsInto dead n) = true) :
    ∃ k ∈ pcs, ∃ after, OnEdge lib i j k mem after ∧ AcceptsFrom lib i post k after := by
  obtain ⟨x,y,f,g,trace,exec⟩ := run.resumes
  cases exec with
  | @cons p ps valid rest =>
    have ret (end₀ : p.next = none) : passed i p.after := by
      rw [←(rest.end_state end₀).1]
      exact run.ok
    have out := target_allowed valid rej.top ret path
    rcases Bool.or_eq_true _ _ |>.mp out with keep | bad
    · cases next : p.next with
      | none => rw [next] at keep; contradiction
      | some k =>
        rw [next] at keep rest
        exact ⟨k,List.contains_iff_mem.mp keep,_,⟨_,_,_,valid,rfl,next,rfl,rfl⟩,run.ok,
          _,_,_,_,_,rest⟩
    exact (rej.never ⟨_,_,_,rest⟩ run.ok bad).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
