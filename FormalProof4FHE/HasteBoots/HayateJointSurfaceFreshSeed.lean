module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFuel

@[expose] public section
/-! Recover private child calls from the recorded Rust passages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustUllbc (End)
open HayateRustUllbcExit (Dispose)
variable {outer inner : Handler S} {cleanup : Dispose} {exit : End} {event : Option Receipt}
    {pc : Option Nat} {gas limit : Nat} {qs : List (Passage S)} {other : Heap} {z : S}
variable {k : Nat} {ev : Receipt}

/-- Everything needed to replay one private invocation. The heaps and
arguments are those of the Rust call after the move of its operands. -/
structure Seed (α S : Type) where
  index : Nat
  start : S
  mem : Heap
  args : List Datum
  answer : Reply
  stop : S
  call : Call α

def rootSeed (entry : Input α S) : Seed α S :=
  ⟨entry.api.id,entry.start,Port.initial entry.api entry.gates entry.heap,
   Port.forwarded entry.api entry.gates,Port.success,entry.stop,entry.call⟩

def nextSeed (pick : Decode α S) (i : Nat) (a : Call α) (p : Passage S)
    (k : Nat) (ev : Receipt) : Seed α S :=
  ⟨k,p.start,ev.taken,ev.request.values,ev.answer,p.stop,pick i a p⟩

def descendant (pick : Decode α S) (i : Nat) (a : Call α) (p : Passage S) :
    Option (Seed α S) := do
  let ev ← p.event
  let ref ← label i p.number
  let k ← body (site i ref).target
  let mark := markAt pick i a p
  if Tick.call ref true mark ∈ p.notes i mark then
    some (nextSeed pick i a p k ev)
  else none

variable {v u : Seed α S}

theorem descendant_eq
    (top : i < count) (valid : p.Valid outer cleanup i)
    (visit : Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p))
    (link : (site i ref).target = .body k) (event : p.event = some ev) :
    descendant pick i a p = some (nextSeed pick i a p k ev) := by
  have tag : label i p.number = some ref := marked valid top visit
  simp only [descendant,event,Option.bind_eq_bind,Option.bind_some,tag,link,body,
    ite_eq_left visit]

theorem descendant_inv (hit : descendant pick i a p = some v) :
    ∃ ref k ev, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) ∧
      (site i ref).target = .body k ∧ p.event = some ev ∧ v = nextSeed pick i a p k ev := by
  unfold descendant at hit
  obtain ⟨ev,event,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ref,tag,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨k,link,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit
  next valid =>
    refine ⟨ref,k,ev,valid,?_,event,(Option.some.inj hit).symm⟩
    cases h : (site i ref).target <;> simp [h,body] at link
    rw [link]
  next => contradiction

def Seed.Trace (lib : Imports S) (fuel depth : Nat) (v : Seed α S) (ps : List (Passage S)) :=
  ∃ post, Frame lib fuel depth v.index v.start v.mem v.args post v.answer v.stop ∧
    passed v.index post ∧ Execution (handler lib fuel depth) lib.cleanup v.index post
      v.stop (some 0) (enter v.index v.mem v.args) v.start ps

def Seed.Reached (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (v : Seed α S) :=
  Reach lib pick entry v.index v.start v.mem v.args v.answer v.stop v.call

theorem Seed.Trace.unique (one : Seed.Trace lib fuel depth v ps)
    (two : Seed.Trace lib gas limit v qs) : ps = qs := by
  obtain ⟨_,_,_,first⟩ := one
  obtain ⟨_,_,_,last⟩ := two
  exact (path_unique first last).2.2

theorem Seed.Trace.child (run : Seed.Trace lib fuel depth v ps) (atStep : p ∈ ps)
    (hit : descendant pick v.index v.call p = some u) :
    ∃ d qs, depth = d+1 ∧ Seed.Trace lib fuel d u qs := by
  obtain ⟨_,frame,_,path⟩ := run
  obtain ⟨before,after,pos⟩ := List.mem_iff_append.mp atStep
  obtain ⟨ref,k,ev,called,link,event,rfl⟩ := descendant_inv hit
  obtain ⟨ev',d,res,e,_,step,child,ok⟩ :=
    (Loop.at_tail path pos).1.nested frame.top link called
  cases Option.some.inj (e.symm.trans event)
  obtain ⟨qs,trace,_⟩ := child.trace
  exact ⟨d,qs,step,res,child,ok,trace⟩

theorem Seed.Reached.child (parent : Seed.Reached lib pick entry v)
    (run : Seed.Trace lib fuel depth v ps) (atStep : p ∈ ps)
    (hit : descendant pick v.index v.call p = some u) :
    Seed.Reached lib pick entry u := by
  obtain ⟨_,frame,ok,path⟩ := run
  obtain ⟨ref,k,ev,called,link,event,rfl⟩ := descendant_inv hit
  exact Reach.child parent frame ok path atStep called link event

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
