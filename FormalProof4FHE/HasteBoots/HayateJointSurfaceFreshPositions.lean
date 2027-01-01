module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortValues

@[expose] public section
/-! Check only the finite operand list at the entered site. -/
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
open HayateRustCalls (Value eval)
open HayateRustMir (markers checks)
variable {q : Projection α S} {env env' : Nat → Value α} {e : Expr} {u : Assembly α S}

theorem at_mark {D : Type} {mark data : D} {b : Bool}
    (hit : Tick.call ref b data ∈ p.notes i mark) : data = mark := by
  rw [Passage.notes,List.mem_append,List.mem_append] at hit
  rcases hit with (early | mid) | last
  · unfold Passage.assignments localReports at early
    split at early
    · contradiction
    · unfold comparison at early
      split at early <;> simp at early
      exact early.2.2
  · unfold Passage.operation emitted at mid
    split at mid
    · unfold callReports at mid
      split at mid <;> simp at mid
      exact mid.2.2
    · split at mid <;> simp at mid
      exact mid.2.2
  · rw [Passage.controls,leaveReports,List.mem_append] at last
    rcases last with seen | done
    · simp at seen
    · unfold closing at done
      split at done
      · split at done
        · unfold markers at done
          split at done <;> simp at done
          exact done.2.2
        · contradiction
      · contradiction

/-- Test only the positions of the chosen operand form. An absent form
has no additional return or wrapper constraints. -/
def positioned (q : Projection α S) (m : Model α) (i : Nat) (a : Call α)
    (p : Passage S) (ref : SiteRef) (c : Call α) (env : Nat → Value α) :=
  ((site i ref).equal = true → c.arg 0 = c.arg 1) ∧
  match (site i ref).operands[ref.form]? with
  | none => True
  | some es => ∀ j : Fin es.length, returnsValue m a env es[j] ∧
      (wrapper i = true → es[j] ≠ .hole →
        c.arg j.val = materialize m a env ((q.residual i a p).arg j.val) es[j])

theorem positioned_iff (plain : serviceName i ref.letter = none) :
    positioned q m i a p ref c env ↔ Fits q m i a p ref c env := by
  constructor
  · rintro ⟨eq,read⟩
    refine ⟨eq,?_,?_⟩
    · intro es get e he
      rw [get] at read
      obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp he
      exact (read ⟨j,lt⟩).1
    · intro used es get j e hit keep
      rw [get] at read
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
      simp only [supplied,plain,Option.isSome_none,Bool.false_eq_true,or_false] at used
      exact (read ⟨j,lt⟩).2 used keep
  · intro fit
    refine ⟨fit.equal,?_⟩
    split
    · trivial
    next es get =>
      intro j
      exact ⟨fit.returned es get _ (List.getElem_mem _),
        fun yes => fit.supplied (.inl yes) es get j.val _ (List.getElem?_eq_getElem j.isLt)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
