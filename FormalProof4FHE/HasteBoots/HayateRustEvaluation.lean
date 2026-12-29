module
public import FormalProof4FHE.HasteBoots.HayateRustAvailable
public import FormalProof4FHE.HasteBoots.HayateRustInterpreter
public import FormalProof4FHE.HasteBoots.HayateRustSource.Slots

@[expose] public section
/-!
# Verifier entry with local result assignment

There is no proof obligation at a call for freshness, prior availability,
the order of nested invocations or the success of an unchecked callee.
These facts are derived from normal control and the return-slot analysis.
The source rules consult the operand vector of the block actually taken.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustEvaluation
open HayateRustMir HayateRustSimulation HayateRustCalls HayateRustFlow
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable HayateRustSource

noncomputable section
variable {α S : Type} {a c : Call α} {model : Model α} {m : Method} {mode : Mode}
    {j k : Journal α} {invoke : Invoke α S} {x y : S} {ts : Log α S}

/-- A call is evaluated against the current local state, using the
selected occurrence's concrete operand vector. -/
structure Arguments (m : Method) (model : Model α) (a : Call α)
    (j : Journal α) (ref : SiteRef) (c : Call α) : Prop where
  read : ∃ es, (m.sites ref.letter).operands[ref.form]? = some es ∧ inputs model a (fetch j) c 0 es
  equal : (m.sites ref.letter).equal = true → c.arg 0 = c.arg 1

theorem present {i : Nat} {es : List Expr}
    (h : inputs model a (fetch j) c i es)
    (ok : ∀ e ∈ es, Needed model a j e) :
    Operands model a j c i es := by
  induction es generalizing i with
  | nil => exact trivial
  | cons e es ih =>
    have rest := ih (i := i+1)
    have now := ok _ List.mem_cons_self
    have tail := fun e he => ok e (List.mem_cons_of_mem _ he)
    cases e <;> simp only [inputs] at h <;> simp only [Needed] at now <;>
      simp only [Operands,Operand]
    case hole => exact ⟨trivial,rest h tail⟩
    case zeroResult => exact ⟨fun zero => ⟨now zero,h.1 zero⟩,rest h.2 tail⟩
    case generator => exact ⟨⟨now.1,now.2,h.1⟩,rest h.2 tail⟩
    all_goals exact ⟨⟨now,h.1⟩,rest h.2 tail⟩

theorem dispatch {ref : SiteRef} (args : Arguments m model a j ref c)
    (ok : Available m model a j ref.letter) :
    Dispatch m model a j ref c := by
  obtain ⟨es,slot,actual⟩ := args.read
  exact ⟨⟨es,slot,present actual (ok.2 es (List.mem_of_getElem? slot))⟩,args.equal,ok.1⟩

inductive Evaluate (m : Method) (model : Model α) (a : Call α) (invoke : Invoke α S) :
    Journal α → S → Log α S → S → Journal α → Prop
  | done (j x : _) : Evaluate m model a invoke j x [] x j
  | test {j x ts y k g : _} (holds : evaluate model a j g = true)
      (tail : Evaluate m model a invoke j x ts y k) :
      Evaluate m model a invoke j x (.test g :: ts) y k
  | passed {j x t ts y k ref c : _}
      (args : Arguments m model a j ref c)
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Evaluate m model a invoke (record m j ref c) t ts y k) :
      Evaluate m model a invoke j x (.call ref true ⟨c,x,t⟩ :: ts) y k
  | failed {j x t ts y k : _} (ref : SiteRef) (c : Call α)
      (tail : Evaluate m model a invoke j t ts y k) :
      Evaluate m model a invoke j x (.call ref false ⟨c,x,t⟩ :: ts) y k

theorem permitted (fits : mode.holds a)
    (h : Evaluate m model a invoke j x ts y k) :
    Permitted mode.keep ts := by
  induction h with
  | done => intro _ hm; cases hm
  | test holds _ ih =>
    intro guard hg
    rcases List.mem_cons.mp hg with eq|hg
    · cases eq; exact Mode.keep_ok fits holds
    · exact ih _ hg
  | passed _ _ _ ih | failed _ _ _ ih =>
    intro guard hg
    rcases List.mem_cons.mp hg with eq|hg
    · cases eq
    · exact ih _ hg

theorem upgrade {other : Invoke α S}
    (strengthen : ∀ {fn c s t}, invoke fn c s t → other fn c s t)
    (h : Evaluate m model a invoke j x ts y k)
    (tests : Timely m model a j ts) (calls : Timeline m model a j (events ts))
    (passed : ∀ e ∈ events ts, e.passed = true) :
    Execute m model a other j x ts y k := by
  induction h with
  | done => exact .done _ _
  | test holds _ ih => exact .test tests.1 holds (ih tests.2 calls passed)
  | passed args child _ ih =>
    exact .passed (dispatch args calls.1) (strengthen child)
      (ih tests calls.2 fun e he => passed e (List.mem_cons_of_mem _ he))
  | failed ref c tail ih =>
    have bad : false = true := passed _ List.mem_cons_self
    cases bad

theorem safe {i : Nat} {r : Register} {other : Invoke α S}
    (strengthen : ∀ {fn c s t}, invoke fn c s t → other fn c s t)
    (path : Walk (methods i) 1 r ts)
    (h : Evaluate (methods i) model a invoke (fun _ => none) x ts y k) :
    Execute (methods i) model a other (fun _ => none) x ts y k := by
  have stable := slots_checked i
  obtain ⟨which,facts,fits,ok⟩ := verified stable a
  have obs := permitted fits h
  have accepted := accepting ⟨a,x,x⟩ (compiled_methods i).clean path obs
  unfold active at accepted
  rw [(compiled_methods i).control] at accepted
  have order := (library i).certified (accepts_widen
    (fun _ hm => (List.mem_filter.mp hm).1) accepted)
  exact upgrade strengthen h (switches stable path) (analyzed fits ok accepted) order.passed

/-- Recursion depth can be chosen independently for each proof. The
total number of block visits and the number of callbacks are unrestricted. -/
def Eval (model : Model α) (fx : Effects α S) : Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, x, y => model.primitive name a ∧ fx.leaf name a x y
  | depth+1, .body id, a, x, y =>
    model.primitive (library id).name a ∧
    ∃ (r : Register) (ts : Log α S) (k : Journal α),
      Walk (methods id) 1 r ts ∧
      Evaluate (methods id) model a (Eval model fx depth) (fun _ => none) x ts y k ∧
      fx.region (library id) a x y (events ts)

def Accepts (model : Model α) (fx : Effects α S) : Invoke α S :=
  fun fn a x y => ∃ depth, Eval model fx depth fn a x y

variable {fx : Effects α S} {fn : Target}

theorem initialized (h : Accepts model fx fn a x y) :
    HayateRustInterpreter.Accepted model fx fn a x y := by
  obtain ⟨depth,h⟩ := h
  refine ⟨depth,?_⟩
  induction depth generalizing fn a x y with
  | zero => cases h
  | succ depth ih =>
    cases fn with
    | foreign name => exact h
    | body i =>
      obtain ⟨result,r,ts,k,path,evals,semantic⟩ := h
      exact ⟨result,r,ts,k,path,safe (fun h => ih h) path evals,semantic⟩

theorem normal (h : Accepts model fx fn a x y) :
    Run library model fx fn a x y :=
  Normal.run compiled_methods (initialized h)

end
end FormalProof4FHE.HasteBoots.HayateRustEvaluation
