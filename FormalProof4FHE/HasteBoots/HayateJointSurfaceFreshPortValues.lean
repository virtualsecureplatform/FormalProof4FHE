module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCoverage

@[expose] public section
/-! Neither verifier forwarder reads a local result slot. -/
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

theorem test_edge {D : Type} {mark : D} (hit : Tick.test g ∈ p.notes i mark) :
    g ∈ (methods i).tests ∧ g.src = p.code.probe ∧ g.dst = nextPC p.next := by
  rw [Passage.notes,List.mem_append,List.mem_append] at hit
  rcases hit with (early | mid) | last
  · unfold Passage.assignments localReports at early
    split at early
    · contradiction
    · unfold comparison at early
      split at early <;> simp at early
  · unfold Passage.operation emitted at mid
    split at mid
    · unfold callReports at mid
      split at mid <;> simp at mid
    · split at mid <;> simp at mid
  · rw [Passage.controls,leaveReports,List.mem_append] at last
    rcases last with seen | done
    · obtain ⟨_,test,eq⟩ := List.mem_map.mp seen
      cases eq
      unfold probes at test
      split at test
      · simpa only [Bool.and_eq_true,beq_iff_eq] using List.mem_filter.mp test
      · contradiction
    · unfold closing at done
      split at done
      · split at done
        · unfold markers at done
          split at done <;> simp at done
        · contradiction
      · contradiction

theorem test_source {D : Type} {mark : D} (hit : Tick.test g ∈ p.notes i mark) :
    g ∈ (methods i).tests :=
  (test_edge hit).1

theorem wrapper_unguarded (port : wrapper i = true) : (methods i).tests = [] := by
  simp only [wrapper,Bool.or_eq_true,beq_iff_eq] at port
  rcases port with rfl|rfl <;> rfl

def portInput : Expr → Bool
  | .arg _ | .absent | .someValue (.arg _) => true
  | _ => false

theorem wrapper_inputs (port : wrapper i = true)
    (get : (site i ref).operands[ref.form]? = some es) :
    es.all portInput = true := by
  have ok : ((site i ref).operands.all (fun xs => xs.all portInput)) = true := by
    simp only [wrapper,Bool.or_eq_true,beq_iff_eq] at port
    unfold site
    rcases port with rfl|rfl <;>
      match ref.letter with
      | 0 => rfl
      | 1 => rfl
      | _+2 => rfl
  exact List.all_eq_true.mp ok es (List.mem_of_getElem? get)

theorem portInput.fixed (v : Value α) (ok : portInput e = true) :
    returnsValue m a env e ∧ materialize m a env v e = materialize m a env' v e := by
  unfold portInput at ok
  split at ok <;> first | contradiction | exact ⟨trivial,rfl⟩

theorem Fits.extend (port : wrapper i = true) (fit : Fits q m i a p ref c env) :
    Fits q m i a p ref c env' := by
  refine ⟨fit.equal,?_,?_⟩
  · intro es get e he
    exact (portInput.fixed (m := m) (a := a) (env := env') (env' := env) (.fields [])
      (List.all_eq_true.mp (wrapper_inputs port get) e he)).1
  · intro supplied es get j e hit keep
    exact (fit.supplied supplied es get j e hit keep).trans (portInput.fixed _
      (List.all_eq_true.mp (wrapper_inputs port get) e (List.mem_of_getElem? hit))).2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
