module
public import FormalProof4FHE.HasteBoots.HayateRustInvocation
public import FormalProof4FHE.HasteBoots.HayateRustExecution
public import FormalProof4FHE.HasteBoots.HayateRustMaterials
public import FormalProof4FHE.HasteBoots.HayateRustIdentity
public import FormalProof4FHE.HasteBoots.HayateRustDirect

@[expose] public section
/-!
# Deriving method contracts from returning register paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustModelChange

open HayateRustMir HayateRustCalls HayateRustRun HayateRustSource
open HayateRustOperands HayateRustAvailable HayateRustLocalSteps HayateRustLocals
open HayateRustControl
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model target : Model α} {fx other : Effects α S}
    {fn : Target} {a : Call α} {x y : S} {m : Method}
    {q : Equations} {ts : Log α S} {j k : Journal α}
    {u v : Invoke α S}
theorem performed (names : model.named = target.named)
    (calls : ∀ {fn c x y}, u fn c x y → v fn c x y)
    (h : Perform q m model a u j x ts y k) :
    Perform q m target a v j x ts y k := by
  induction h with
  | done => exact .done _ _
  | test test _ ih =>
    rw [condition,value,eval_eq names] at test
    exact .test test ih
  | passed read same call _ ih =>
    rw [inputs_eq names] at read
    exact .passed read same (calls call) ih
  | failed ref c _ ih => exact .failed ref c ih

/-- Recover the older per-method predicates from the concrete leaf operations
    and the child executions of each returning frame. The same local reads,
    control path and journal are used at every depth. -/
theorem refine (names : model.named = target.named)
    (leaf : ∀ n c x y, fx.leaf n c x y → target.primitive n c ∧ other.leaf n c x y)
    (frame : ∀ i c x y es, fx.region (library i) c x y es →
      Run library model fx (.body i) c x y →
      target.primitive (library i).name c ∧ other.region (library i) c x y es)
    (h : Accepts model fx fn a x y) : Accepts target other fn a x y := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing fn a x y with
  | zero => cases h
  | succ depth ih =>
    cases fn with
    | foreign name => exact leaf name a x y h.2
    | body i =>
      have run := HayateRustControl.normal
        (show Accepts model fx (.body i) a x y from ⟨depth+1,h⟩)
      obtain ⟨_,r,ts,k,path,read,semantic⟩ := h
      obtain ⟨base,region⟩ := frame i a x y _ semantic run
      exact ⟨base,r,ts,k,path,performed names (fun h => ih h) read,region⟩
open HayateRustChecks HayateRustDirect HayateRustEntry HayateRustIdentity

/-- The following methods are leaves of the release extraction. -/
def imports := [resolver,nandStatements,decomp true,decomp false,digits,keyDigits,
  special,borrowCount,groupCheck,param,getter,HayateRustOpening.compare]

theorem separated (i : Fin HayateRustSource.count) :
    (library i.val).name ∉ imports := by
  revert i
  decide +kernel

theorem outside (i : Nat) {n : String} (h : n ∈ imports) : (library i).name ≠ n := by
  rw [indexed i]
  intro e
  exact separated (canon i) (by rw [e];exact h)

theorem selected {i : Nat} {b : Bool} (h : (library i).name = publicOracles b) :
    i = if b then mainOracles.id else switchOracles.id := by
  let j := if b then mainOracles.id else switchOracles.id
  have eq : (library i).name = (library j).name := by rw [h];cases b <;> rfl
  have same := unique (canon i) (canon j) (by rwa [← indexed,← indexed])
  have valid : j < HayateRustSource.count := by cases b <;> decide +kernel
  have pos : j ≠ 0 := by cases b <;> decide +kernel
  apply_fun Fin.val at same
  change i = j
  simp only [canon,dite_eq_left valid] at same
  split at same
  · exact same
  · exact False.elim (pos same.symm)

theorem root_columns {i : Nat} {b : Bool} (h : (library i).name = publicOracles b)
    (exec : Run library model fx (.body i) a x y) :
    ∃ u v c, c.arg 0 = a.arg 0 ∧ c.arg 1 = (a.arg 1).get (if b then 0 else 2) ∧
      a.out = c.out ∧ fx.leaf HayateRustMaterials.keyColumns c u v := by
  rw [selected h] at exec
  obtain ⟨u,v,c,hp,hk,ho,call⟩ := HayateRustMaterials.oracles (b := b) exec
  cases call with
  | foreign _ step => exact ⟨u,v,c,hp,hk,ho,step⟩
end
end FormalProof4FHE.HasteBoots.HayateRustModelChange
