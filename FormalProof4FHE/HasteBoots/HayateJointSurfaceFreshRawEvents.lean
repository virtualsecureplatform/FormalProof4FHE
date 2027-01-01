module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortLinked

@[expose] public section
/-! Read the successful call order and state boundaries directly from a raw execution. -/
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
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}

theorem sparse_events (shape : Sparse mark ts) :
    events ts = [] ∨ ∃ ref flag, Tick.call ref flag mark ∈ ts ∧
      events ts = [⟨ref.letter,flag,mark⟩] := by
  obtain ⟨front,back,mid,one,rfl⟩ := shape
  rw [events_append,events_append,events_test,events_test,List.nil_append,List.append_nil]
  rcases one with rfl | ⟨ref,b,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ref,b,by simp,rfl⟩

theorem raw_order (boundary : Cells.Boundary lib)
    (frame : Frame lib fuel depth i x mem xs post ans y) (ret : passed i post)
    (trace : Execution (handler lib fuel depth) lib.cleanup i post y
      (some 0) (enter i mem xs) x ps) (label : Passage S → D) (initial : D) :
    Follows (library i).plan (events (journal i label ps)) := by
  have steps := frame.walk boundary.cleanup.safe ret trace (by
    intro p member
    obtain ⟨before,rest,eq⟩ := List.append_of_mem member
    exact boundary.changes.safe (Loop.at_tail trace eq).1) label
  have path := accepting initial (compiled_methods i).clean steps
    (onGuard := fun _ => true) (fun _ _ => rfl)
  unfold HayateRustSimulation.active at path
  rw [(compiled_methods i).control] at path
  exact (library i).certified (HayateRustCalls.accepts_widen
    (fun _ mem => (List.mem_filter.mp mem).1) path)

theorem raw_across (boundary : Cells.Boundary lib) (top : i < count)
    (trace : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (pick : Decode α S) (a : Call α) :
    Across x (events (journal i (markAt pick i a) ps)) y := by
  induction trace with
  | done => exact .nil _
  | @cons p ps valid rest ih =>
    rw [journal,List.flatMap_cons,events_append]
    rcases sparse_events (valid.sparse top (markAt pick i a p)) with quiet | ⟨ref,flag,_,only⟩
    · rw [quiet,List.nil_append,←boundary.changes.idle top valid quiet]
      exact ih
    · rw [only,List.singleton_append]
      exact .cons _ _ _ ih

theorem raw_source (top : i < count)
    (trace : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (seen : e ∈ events (journal i (markAt pick i a) ps)) :
    ∃ p ∈ ps, ∃ ref, Tick.call ref e.passed (markAt pick i a p) ∈ p.notes i (markAt pick i a p) ∧
      e.letter = ref.letter ∧ e.data = markAt pick i a p := by
  induction trace with
  | done => cases seen
  | @cons p ps valid rest ih =>
    rw [journal,List.flatMap_cons,events_append] at seen
    rcases List.mem_append.mp seen with here | later
    · rcases sparse_events (valid.sparse top (markAt pick i a p)) with quiet | ⟨ref,flag,hit,only⟩
      · rw [quiet] at here
        cases here
      rw [only,List.mem_singleton] at here
      subst e
      exact ⟨p,List.mem_cons_self,ref,hit,rfl,rfl⟩
    · obtain ⟨q,mem,ref,hit⟩ := ih later
      exact ⟨q,List.mem_cons_of_mem _ mem,ref,hit⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
