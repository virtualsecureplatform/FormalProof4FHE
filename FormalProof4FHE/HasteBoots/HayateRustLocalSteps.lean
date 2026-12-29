module
public import FormalProof4FHE.HasteBoots.HayateRustLocals
public import FormalProof4FHE.HasteBoots.HayateRustEvaluation

@[expose] public section
/-!
# Evaluation at the concrete call and switch locations

The proof instantiates the local equations at the precise point of
each observation in the raw block walk, including any number of parallel
callbacks. No expanded operand vector is supplied by the caller.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLocalSteps
open HayateRustMir HayateRustLocals HayateRustCalls HayateRustRun
open HayateRustOperands HayateRustAvailable

noncomputable section
variable {D : Type} {m : Method} {q : Equations}

def Linked (q : Equations) (m : Method) : Tick D → Prop
  | .test g => q.probe g = g.expr
  | .call ref _ _ => (m.sites ref.letter).operands[ref.form]? = some (q.operands ref)

def Covered (q : Equations) (m : Method) (ts : List (Tick D)) : Prop :=
  ∀ tk ∈ ts, Linked q m tk

theorem append {xs ys : List (Tick D)} (hx : Covered q m xs) (hy : Covered q m ys) :
    Covered q m (xs ++ ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

theorem direct {ref : SiteRef} (ok : matchSite q m ref = true) (x : D) (b : Bool) :
    Covered q m [.call ref b x] := by
  intro e h
  obtain rfl := List.mem_singleton.mp h
  rw [Linked]
  exact of_decide_eq_true ok

theorem workers {w : Option SiteRef} {ts : List (Tick D)}
    (ok : matchOption q m w = true) (run : Workers w ts) : Covered q m ts := by
  intro x hx
  cases run with
  | none => cases hx
  | callbacks r xs =>
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    rw [Linked]
    exact of_decide_eq_true (show matchSite q m r = true from ok)

theorem instruction {op : Instruction} {s t : Register} {ts : List (Tick D)}
    (ok : matchInstruction q m op = true) (h : Step op s ts t) :
    Covered q m ts := by
  cases h with
  | put | unwrap => intro _ hm; cases hm
  | visit r ref d => exact direct ok _ _
  | invoke _ _ _ _ _ _ calls =>
    obtain ⟨call,loop⟩ := Bool.and_eq_true_iff.mp ok
    exact append (workers loop calls) (direct call _ _)

theorem instructions {ops : List Instruction} {s t : Register} {ts : List (Tick D)}
    (ok : ops.all (matchInstruction q m) = true) (h : Steps ops s ts t) :
    Covered q m ts := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons first _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact append (instruction a first) (ih b)

theorem ends {b : Block} {r : Register} {ts : List (Tick D)} {dst : Nat}
    {targets : Destinations} (checksOk : ∀ g ∈ m.tests, q.probe g = g.expr)
    (ok : matchArms q m targets = true) (h : Exit m b r targets ts dst) :
    Covered q m ts := by
  cases h with
  | goto => intro _ hm; cases hm
  | @branch arms arm d taken test =>
    apply append
    · intro x hx
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      exact checksOk g (List.mem_filter.mp hg).1
    · have guard := List.all_eq_true.mp ok arm taken
      cases spec : arm.marker with
      | none => intro _ hm; cases hm
      | some r =>
        change matchOption q m arm.marker = true at guard
        rw [spec] at guard
        exact direct guard _ _

theorem follows {pc : Nat} {r : Register} {ts : List (Tick D)}
    (ok : checked q m = true) (run : Walk m pc r ts) :
    Covered q m ts := by
  obtain ⟨obs,gs⟩ := Bool.and_eq_true_iff.mp ok
  induction run with
  | done => intro _ hm; cases hm
  | enter member body term _ ih =>
    obtain ⟨ops,targets⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp obs _ member)
    exact append (append (instructions ops body)
      (ends (fun g hg => of_decide_eq_true (List.all_eq_true.mp gs g hg)) targets term)) ih

def condition {α : Type} (q : Equations) (model : Model α) (a : Call α)
    (j : Journal α) (g : Guard) :=
  g.admits (value model a j (q.probe g)).tag

/-- Point-specific call semantics on the immutable register equations.
A caller cannot select a different operand vector from the same label. -/
inductive Perform {α S : Type} (q : Equations) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) : Journal α → S → Log α S → S → Journal α → Prop
  | done (j x) : Perform q m model a invoke j x [] x j
  | test {j x ts y k g}
      (holds : condition q model a j g = true)
      (tail : Perform q m model a invoke j x ts y k) :
      Perform q m model a invoke j x (.test g :: ts) y k
  | passed {j x t ts y k ref c}
      (read : inputs model a (fetch j) c 0 (q.operands ref))
      (matched : (m.sites ref.letter).equal = true → c.arg 0 = c.arg 1)
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Perform q m model a invoke (record m j ref c) t ts y k) :
      Perform q m model a invoke j x (.call ref true ⟨c,x,t⟩ :: ts) y k
  | failed {j x t ts y k} (ref : SiteRef) (c : Call α)
      (tail : Perform q m model a invoke j t ts y k) :
      Perform q m model a invoke j x (.call ref false ⟨c,x,t⟩ :: ts) y k

variable {α S : Type} {model : Model α} {a : Call α} {j k : Journal α}
    {ts : Log α S} {x y : S} {invoke other : Invoke α S}

theorem performed (strengthen : ∀ {fn c s t}, invoke fn c s t → other fn c s t)
    (relation : Covered q m ts) (h : Perform q m model a invoke j x ts y k) :
    HayateRustEvaluation.Evaluate m model a other j x ts y k := by
  induction h with
  | done => exact .done _ _
  | test holds tail ih =>
    have ready := relation _ List.mem_cons_self
    unfold condition at holds
    rw [Linked] at ready
    rw [ready] at holds
    exact .test holds (ih (fun e he => relation e (List.mem_cons_of_mem _ he)))
  | passed read matched child _ ih =>
    have slot := relation _ List.mem_cons_self
    rw [Linked] at slot
    exact .passed ⟨⟨_,slot,read⟩,matched⟩ (strengthen child)
      (ih (fun e he => relation e (List.mem_cons_of_mem _ he)))
  | failed r c _ ih =>
    exact .failed r c (ih (fun e he => relation e (List.mem_cons_of_mem _ he)))

end
end FormalProof4FHE.HasteBoots.HayateRustLocalSteps
