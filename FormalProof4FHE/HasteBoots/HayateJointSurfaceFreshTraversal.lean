module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSeed

@[expose] public section
/-! Finite traversal of the successful evaluator stack. -/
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
variable {v u : Seed α S} {all : List (Passage S)}

/-- The passages of one successful frame are uniquely specified even
though the heap stores functions. -/
def readFrame (lib : Imports S) (fuel depth : Nat) (v : Seed α S) : List (Passage S) :=
  if h : ∃ ps, Seed.Trace lib fuel depth v ps then h.choose else []

theorem Seed.Trace.read (ok : Seed.Trace lib fuel depth v ps) :
    readFrame lib fuel depth v = ps := by
  rw [readFrame,dite_eq_left (show ∃ ps, Seed.Trace lib fuel depth v ps from ⟨_,ok⟩)]
  exact Seed.Trace.unique (Classical.choose_spec _) ok

structure Visit (α S : Type) where
  depth : Nat
  seed : Seed α S
  steps : List (Passage S)

def descendants (pick : Decode α S) (v : Seed α S) (ps : List (Passage S)) :=
  ps.filterMap (descendant pick v.index v.call)

/-- A finite preorder traversal of the evaluator stack. Only the
passages of a successful invocation can add children. -/
def visits (lib : Imports S) (pick : Decode α S) (fuel : Nat) : Nat → Seed α S → List (Visit α S)
  | 0, v => [⟨0,v,readFrame lib fuel 0 v⟩]
  | d+1, v =>
    let steps := readFrame lib fuel (d+1) v
    ⟨d+1,v,steps⟩ ::
      (descendants pick v steps).flatMap (visits lib pick fuel d)

theorem Seed.Trace.head (ok : Seed.Trace lib fuel depth v ps) :
    Visit.mk depth v ps ∈ visits lib pick fuel depth v := by
  cases depth <;> simp only [visits,ok.read,List.mem_cons_self]

theorem Seed.Trace.subtree (ok : Seed.Trace lib fuel (depth+1) v ps)
    (atStep : p ∈ ps) (hit : descendant pick v.index v.call p = some u) :
    visits lib pick fuel depth u ⊆ visits lib pick fuel (depth+1) v := by
  intro item mem
  rw [visits,ok.read]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨u,List.mem_filterMap.mpr ⟨p,atStep,hit⟩,mem⟩)

theorem visitors (run : Seed.Trace lib fuel depth v ps) (parent : Seed.Reached lib pick entry v)
    {item : Visit α S} (hit : item ∈ visits lib pick fuel depth v) :
    Seed.Reached lib pick entry item.seed ∧
    Seed.Trace lib fuel item.depth item.seed item.steps ∧
    visits lib pick fuel item.depth item.seed ⊆ visits lib pick fuel depth v := by
  induction depth generalizing v ps with
  | zero =>
    rw [visits,run.read,List.mem_singleton] at hit
    subst item
    exact ⟨parent,run,List.Subset.refl _⟩
  | succ depth ih =>
    rw [visits,run.read,List.mem_cons] at hit
    rcases hit with rfl | rest
    · exact ⟨parent,run,List.Subset.refl _⟩
    obtain ⟨child,member,there⟩ := List.mem_flatMap.mp rest
    obtain ⟨p,atStep,step⟩ := List.mem_filterMap.mp member
    obtain ⟨d,qs,eq,ok⟩ := run.child atStep step
    cases Nat.succ.inj eq
    obtain ⟨a,b,c⟩ := ih ok (parent.child run atStep step) there
    exact ⟨a,b,fun _ h => run.subtree atStep step (c h)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
