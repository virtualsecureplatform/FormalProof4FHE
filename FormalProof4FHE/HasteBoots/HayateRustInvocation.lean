module
public import FormalProof4FHE.HasteBoots.HayateRustControl

@[expose] public section
/-!
# Recovering child executions at the original block semantics

An accepting block walk gives a normal execution of each required callee,
including its own local-register equations and the exact boundary states.
This permits composing independently checked callers and callees.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInvocation

open HayateRustMir HayateRustCalls HayateRustRun HayateRustSource
open HayateRustOperands HayateRustAvailable HayateRustLocalSteps HayateRustLocals
open HayateRustControl

noncomputable section
variable {α S : Type} {model : Model α} {fx other : Effects α S}
    {fn : Target} {a : Call α} {x y : S} {m : Method}
    {q : Equations} {ts : Log α S} {j k : Journal α}
    {u v : Invoke α S} {id : Nat} {depth : Nat}
theorem changeCalls (f : ∀ {fn c x y}, u fn c x y → v fn c x y)
    (h : Perform q m model a u j x ts y k) :
    Perform q m model a v j x ts y k := by
  induction h with
  | done => exact .done _ _
  | test test _ ih => exact .test test ih
  | passed read same call _ ih => exact .passed read same (f call) ih
  | failed ref c _ ih => exact .failed ref c ih

theorem children (h : Perform q m model a u j x ts y k) :
    ∀ e ∈ events ts, e.passed = true →
      u (m.sites e.letter).target e.data.call e.data.start e.data.stop := by
  induction h with
  | done => simp [events]
  | test _ _ ih => exact ih
  | passed _ _ call _ ih =>
    intro e he pass
    rcases List.mem_cons.mp he with eq | tail
    · subst e
      exact call
    · exact ih _ tail pass
  | failed ref c _ ih =>
    intro e he pass
    rcases List.mem_cons.mp he with eq | tail
    · subst e
      cases pass
    · exact ih _ tail pass

theorem refineCalls
    (leaf : ∀ n c x y, fx.leaf n c x y → other.leaf n c x y)
    (frame : ∀ body c x y es, fx.region body c x y es →
      (∀ e ∈ es, e.passed = true → Accepts model fx (body.sites e.letter).target
        e.data.call e.data.start e.data.stop) → other.region body c x y es)
    (h : Accepts model fx fn a x y) : Accepts model other fn a x y := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing fn a x y with
  | zero => cases h
  | succ depth ih =>
    cases fn with
    | foreign name => exact ⟨h.1,leaf _ _ _ _ h.2⟩
    | body i =>
      obtain ⟨result,r,ts,k,path,read,semantic⟩ := h
      refine ⟨result,r,ts,k,path,changeCalls (fun h => ih h) read,
        frame _ _ _ _ _ semantic ?_⟩
      intro e he pass
      have call := children read e he pass
      rw [(compiled_methods i).table] at call
      exact ⟨depth,call⟩
def detailed (m : Model α) (fx : Effects α S) : Effects α S where
  leaf := fx.leaf
  region body c x y es :=
    fx.region body c x y es ∧
    ∀ e ∈ es, e.passed = true → Accepts m fx (body.sites e.letter).target
      e.data.call e.data.start e.data.stop

theorem frame (h : Accepts model fx (.body id) a x y) :
    ∃ (r : Local α) (es : List (Line α S)),
      HayateRustFlow.Accepts ((library id).active model a r) es ∧
      HayateRustFlow.Follows (library id).plan es ∧ Across x es y ∧
      ∀ e ∈ es, Bound model a r ((library id).sites e.letter) e.letter e.data.call ∧
        Accepts model fx ((library id).sites e.letter).target e.data.call e.data.start e.data.stop := by
  have run : Accepts model (detailed model fx) (.body id) a x y :=
    refineCalls (fx := fx) (fun _ _ _ _ p => p) (fun _ _ _ _ _ p q => ⟨p,q⟩) h
  cases normal run with
  | frame r es _ spec path seq args _ =>
    have order := (library id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) path)
    exact ⟨r,es,path,order,seq,fun e he =>
      ⟨args e he (order.passed e he),spec.2 e he (order.passed e he)⟩⟩

theorem external {n : String} (h : Accepts model fx (.foreign n) a x y) :
    fx.leaf n a x y := by
  cases normal h with
  | foreign _ call => exact call
end
end FormalProof4FHE.HasteBoots.HayateRustInvocation
