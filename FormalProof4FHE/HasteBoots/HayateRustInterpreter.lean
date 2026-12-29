module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks
public import FormalProof4FHE.HasteBoots.HayateRustOperands

@[expose] public section
/-!
# Concrete verifier entry into the Rust basic blocks

The input consists of typed arguments, external operations, and a finite
normal execution. The generated projection theorem covers every selected
callee of every entry, including separate monomorphizations.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInterpreter
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustSource
open HayateRustMir HayateRustOperands

noncomputable section
variable {α S : Type}

abbrev Accepted (model : Model α) (fx : Effects α S) :=
  Normal methods library model fx

variable {model : Model α} {fx : Effects α S} {a : Call α} {x y : S} {id : Nat}

theorem run (h : Accepted model fx (.body id) a x y) :
    Run library model fx (.body id) a x y := Normal.run compiled_methods h

/-- Every checked event in the original execution passed. An ignored
error, a return without the required checks or a skipped mandatory site
would contradict the same kernel-checked invariant. -/
theorem normal_order {r : Register} {ts : List (Tick (Span α S))}
    (path : Walk (methods id) 1 r ts) {depth : Nat} {k : Journal α}
    (evals : Execute (methods id) model a (Executes methods library model fx depth)
      (fun _ => none) x ts y k) :
    Follows (library id).plan (events ts) ∧
    ∀ e ∈ events ts, e.passed = true ∧
      Bound model a (fetch k) ((library id).sites e.letter) e.letter e.data.call ∧
      Normal methods library model fx ((library id).sites e.letter).target
        e.data.call e.data.start e.data.stop := by
  have linked := compiled_methods id
  have trace := HayateRustSimulation.accepting ⟨a,x,x⟩ linked.clean path evals.guards
  have follows : Follows (library id).plan (events ts) := by
    apply (library id).certified
    rw [← linked.control]
    exact accepts_widen (fun _ hm => (List.mem_filter.mp hm).1) trace
  refine ⟨follows,?_⟩
  intro e he
  have pass := follows.passed e he
  have checked := evals.calls e he pass
  rw [← linked.table]
  exact ⟨pass,checked.1,depth,checked.2⟩

end
end FormalProof4FHE.HasteBoots.HayateRustInterpreter
