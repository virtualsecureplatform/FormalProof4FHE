module
public import FormalProof4FHE.HasteBoots.HayateRustLocalSteps
public import FormalProof4FHE.HasteBoots.HayateRustSource.Locals

@[expose] public section
/-!
# Successful returns of the extracted Rust verifier

Normal execution uses the monomorphized basic blocks, Rust locals, and
the selected operational semantics for the kernels and external calls.
The proof derives the abstract checked path and every call-site
projection. No prover or transcript construction occurs in this input.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustControl
open HayateRustMir HayateRustCalls HayateRustRun HayateRustSource
open HayateRustOperands HayateRustAvailable HayateRustLocalSteps

noncomputable section
variable {α S : Type}

def Executes (model : Model α) (fx : Effects α S) : Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, x, y => model.primitive name a ∧ fx.leaf name a x y
  | depth+1, .body id, a, x, y =>
    model.primitive (library id).name a ∧
    ∃ (r : Register) (ts : Log α S) (k : Journal α),
      Walk (methods id) 1 r ts ∧
      Perform (equations id) (methods id) model a (Executes model fx depth)
        (fun _ => none) x ts y k ∧
      fx.region (library id) a x y (events ts)

def Accepts (model : Model α) (fx : Effects α S) : Invoke α S :=
  fun fn a x y => ∃ depth, Executes model fx depth fn a x y

variable {model : Model α} {fx : Effects α S} {fn : Target} {a : Call α} {x y : S}

theorem evaluated (h : Accepts model fx fn a x y) :
    HayateRustEvaluation.Accepts model fx fn a x y := by
  obtain ⟨depth,h⟩ := h
  refine ⟨depth,?_⟩
  induction depth generalizing fn a x y with
  | zero => cases h
  | succ depth ih =>
    cases fn with
    | foreign name => exact h
    | body i =>
      obtain ⟨result,r,ts,k,path,reads,semantic⟩ := h
      have checked := follows (operands_checked i) path
      exact ⟨result,r,ts,k,path,performed (fun h => ih h) checked reads,semantic⟩

theorem normal (h : Accepts model fx fn a x y) :
    Run library model fx fn a x y :=
  HayateRustEvaluation.normal (evaluated h)

end
end FormalProof4FHE.HasteBoots.HayateRustControl
