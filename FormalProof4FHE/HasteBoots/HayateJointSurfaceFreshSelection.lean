module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFits

@[expose] public section
/-! The installed port can only replace a call in its own forwarding method. -/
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
open HayateRustCalls (Value eval inputs)
open HayateRustOperands (fetch Preserved)
variable {env : Nat → Value α} {loose : Nat → Value α}
    {e : Expr} {idx : Nat} {out : Value α} {info : α}
variable {q : Projection α S} {letter : Nat} {name : String} {h : Handler S}
    {cleanup : HayateRustUllbcExit.Dispose}

def SameCalls (q : Projection α S) (m : Model α) (pick : Decode α S) :=
  ∀ i, wrapper i = false → pick i = q.point m i

theorem wrapper_ordinary (atPort : wrapper i = true) (letter : Nat) :
    serviceName i letter = none := by
  simp only [wrapper,Bool.or_eq_true,beq_iff_eq] at atPort
  rcases atPort with rfl|rfl <;>
    match letter with
    | 0 => rfl
    | 1 => rfl
    | _+2 => rfl

theorem SameCalls.saved (same : SameCalls q m pick)
    (run : Execution h cleanup i post y (some 0) mem x ps) (pos : ps = pre ++ p :: tail)
    (top : i < count) (plain : wrapper i = false) :
    Preserved (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))
      (complete (q.results i a)) := by
  have eq : markAt pick i a = markAt (q.point m) i a := by
    funext step
    rw [markAt,markAt,same i plain]
  rw [eq]
  exact q.prior_results run pos top

theorem SameCalls.probe (same : SameCalls q m pick)
    (valid : p.Valid h cleanup i) (top : i < count)
    (prior : wrapper i = false → Preserved reg (complete (q.results i a)))
    (pos : p.notes i (markAt pick i a p) = before ++ .test g :: more)
    (plain : wrapper i = false) :
    Preserved (scan (methods i) reg before) (complete (q.results i a)) := by
  refine scan_preserves (prior plain) ?_
  intro ref span hit store
  have stamped : Tick.call ref true span ∈ p.notes i (markAt pick i a p) := by
    rw [pos]
    exact List.mem_append_left _ hit
  rw [markAt,same i plain] at stamped
  exact q.retained top valid stamped store

theorem SameCalls.service (same : SameCalls q m pick) (tag : label i p.number = some ref)
    (dest : (site i ref).target = .foreign name) (special : name ∈ primitiveNames) :
    pick i a p = q.service i a ref.letter name := by
  have plain : wrapper i = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have named := serviceName.named dest special
    rw [wrapper_ordinary bad] at named
    contradiction
  rw [same i plain]
  exact q.named tag dest special

open Erasure (State)
open Logged (Router)
theorem decode_same {T : Type} {table : Router α T}
    (proj : Projection α (State α T))
    (route : ∀ i j x mem req, Routed i j (table.select i j x mem req)) :
    SameCalls proj m (decode table (proj.point m)) := by
  intro i plain
  funext a step
  rw [decode]
  cases ev : step.event with
  | none => rfl
  | some input =>
    have ok := route i step.number (Erasure.project step.start) input.taken input.request
    have quiet : port i step.number = false := by
      change (wrapper i && _) = false
      rw [plain,Bool.false_and]
    change boundCall _ (table.select i step.number (Erasure.project step.start)
      input.taken input.request) = _
    cases hit : table.select i step.number (Erasure.project step.start)
        input.taken input.request <;> try rfl
    rw [hit,Routed,quiet] at ok
    contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
