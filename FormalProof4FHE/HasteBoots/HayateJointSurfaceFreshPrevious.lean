module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshProjection

@[expose] public section
/-! Only earlier saved calls contribute to the Rust operand journal. -/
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

def wrapper (i : Nat) := i == plainEntry.id || i == liftEntry.id

/-- A completed journal can be used for ordinary expression evaluation.
The two PCS forwarders get their actual call from the port. Neither
forwarder reads any saved result. -/
def Allowed (q : Projection α S) (i : Nat) (a : Call α) (env : Nat → Value α) :=
  wrapper i = true ∨ env = q.results i a

theorem Allowed.extend (q : Projection α S) (i : Nat) (a : Call α) (reg : Journal α)
    (agree : wrapper i = false → Preserved reg (complete (q.results i a))) :
    ∃ env, Allowed q i a env ∧ Preserved reg (complete env) := by
  cases e : wrapper i with
  | false => exact ⟨_,.inr rfl,agree e⟩
  | true =>
    refine ⟨fetch reg,.inl e,?_⟩
    intro j v read
    simp only [complete,fetch,read,Option.getD_some]

theorem scan_preserves (old : Preserved reg (complete env))
    (stored : ∀ ref span, Tick.call ref true span ∈ ticks →
      (code.sites ref.letter).once = true → span.call.out = env ref.letter) :
    Preserved (scan code reg ticks) (complete env) := by
  induction ticks generalizing reg with
  | nil => exact old
  | cons tick ticks ih =>
    have next := fun ref span mem => stored ref span (List.mem_cons_of_mem _ mem)
    cases tick with
    | test => exact ih old next
    | call ref flag data =>
      refine ih ?_ next
      cases flag with
      | false => exact old
      | true =>
        intro idx v hit
        simp only [writeResult,ite_true,HayateRustOperands.record] at hit
        split at hit
        · rename_i cond
          obtain ⟨once,eq⟩ := Bool.and_eq_true_iff.mp cond
          have slot := beq_iff_eq.mp eq
          subst idx
          rw [complete,←stored ref data List.mem_cons_self once]
          exact hit
        exact old idx v hit

theorem Projection.retained (q : Projection α S) (top : i < count)
    (valid : p.Valid h cleanup i)
    (call : Tick.call ref true span ∈ p.notes i (markAt (q.point m) i a p))
    (store : ((methods i).sites ref.letter).once = true) :
    span.call.out = q.results i a ref.letter := by
  have tag := marked valid top call
  have sparse := valid.sparse top (markAt (q.point m) i a p)
  obtain ⟨gs,hs,mid,one,same⟩ := sparse
  rw [same] at call
  simp only [List.mem_append,List.mem_map] at call
  have exactCall : Tick.call ref true span ∈ mid := by
    rcases call with ((⟨_,_,bad⟩|hit)|⟨_,_,bad⟩)
    · contradiction
    · exact hit
    contradiction
  rcases one with rfl | ⟨other,flag,rfl⟩
  · contradiction
  simp only [List.mem_singleton] at exactCall
  cases exactCall
  exact q.saved tag store

theorem Projection.prior_results (q : Projection α S)
    (run : Execution h cleanup i post y (some 0) mem x ps) (pos : ps = pre ++ p :: tail)
    (top : i < count) :
    Preserved (scan (methods i) (fun _ => none) (journal i (markAt (q.point m) i a) pre))
      (complete (q.results i a)) := by
  refine scan_preserves (by intro j v bad; contradiction) ?_
  intro ref span seen store
  obtain ⟨step,inside,call⟩ := List.mem_flatMap.mp seen
  have member : step ∈ ps := pos ▸ List.mem_append_left _ inside
  obtain ⟨_,_,eq⟩ := List.append_of_mem member
  have valid := (Loop.at_tail run eq).1
  exact q.retained top valid call store

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
