module
public import FormalProof4FHE.HasteBoots.HayateRustSimulation

@[expose] public section
/-!
# Actual argument slots in a normal Rust invocation

Process each call before the next block runs. An operand can use an
earlier returned value only after that call has written the local result.
A conditional operand only reads the branch taken. A site with several
syntactic argument vectors takes its vector from the current basic block.
Unknown operands remain unconstrained throughout.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOperands
open HayateRustMir HayateRustSimulation HayateRustCalls HayateRustFlow HayateRustRun

noncomputable section
variable {α S : Type}

abbrev Journal (α : Type) := Nat → Option (Value α)

def fetch (j : Journal α) : Local α := fun i => (j i).getD (.fields [])

def Preserved (j k : Journal α) : Prop :=
  ∀ i v, j i = some v → k i = some v

variable {j k t : Journal α} {model : Model α} {a c : Call α}

theorem Preserved.self (j : Journal α) : Preserved j j := fun _ _ eq => eq

theorem Preserved.trans (a : Preserved j k) (b : Preserved k t) : Preserved j t :=
  fun i v h => b i v (a i v h)

def value (m : Model α) (a : Call α) (j : Journal α) :=
  eval m a (fetch j)

def Ready (m : Model α) (a : Call α) (j : Journal α) : Expr → Prop
  | .ret i => ∃ v, j i = some v
  | .select cond y n =>
    Ready m a j cond ∧
      (if (value m a j cond).tag = 1 then Ready m a j y else Ready m a j n)
  | .someValue x | .present x | .field _ x | .length x | .firstOracle x
  | .result x | .zeroResult x | .logTwo x | .rounded x | .u32 x => Ready m a j x
  | .add x y | .mul x y | .quotient x y | .sub x y | .shl x y | .idx x y
  | .width x y | .remaining x y | .generator x y | .pair x y | .prepend x y
  | .saturated x y | .unequal x y | .ge x y => Ready m a j x ∧ Ready m a j y
  | _ => True

theorem Ready.stable (later : Preserved j k) {e : Expr} (ok : Ready model a j e) :
    value model a j e = eval model a (fetch k) e := by
  unfold value
  induction e with
  | ret i =>
    obtain ⟨v,h⟩ := ok
    simp only [eval,fetch,h,later i v h]
  | select cond y n ih iy ino =>
    rw [Ready] at ok
    unfold value at ok
    rw [eval,eval,← ih ok.1]
    split
    · next h => exact iy (by simpa only [ite_eq_left h] using ok.2)
    · next h => exact ino (by simpa only [ite_eq_right h] using ok.2)
  | someValue _ ih | present _ ih | field _ _ ih | length _ ih
  | result _ ih | zeroResult _ ih | logTwo _ ih | rounded _ ih | u32 _ ih =>
    rw [Ready] at ok
    rw [eval,eval,ih ok]
  | add _ _ ix iy | mul _ _ ix iy | quotient _ _ ix iy | sub _ _ ix iy
  | shl _ _ ix iy | idx _ _ ix iy | width _ _ ix iy | remaining _ _ ix iy
  | pair _ _ ix iy | prepend _ _ ix iy | saturated _ _ ix iy
  | unequal _ _ ix iy | ge _ _ ix iy =>
    rw [Ready] at ok
    rw [eval,eval,ix ok.1,iy ok.2]
  | _ => rfl

/-- Partial specifications are used only in their actual slots. The
oracle argument identifies its parameter, a generator can have either
Goldilocks representation, and the zero-BEEP summary applies only in the
disabled arm. -/
def Operand (m : Model α) (a : Call α) (j : Journal α) (c : Call α) (i : Nat) :
    Expr → Prop
  | .hole => True
  | .result x => Ready m a j x ∧ a.out = value m a j x
  | .zeroResult x => a.arg 6 = .word 0 → Ready m a j x ∧ a.out = value m a j x
  | .generator p n => Ready m a j p ∧ Ready m a j n ∧
      Generator (value m a j p) (value m a j n).num (c.arg i)
  | .firstOracle par => Ready m a j par ∧
      ((c.arg i).get 0).get 0 = value m a j par
  | x => Ready m a j x ∧ c.arg i = value m a j x

def Operands (m : Model α) (a : Call α) (j : Journal α) (c : Call α) :
    Nat → List Expr → Prop
  | _, [] => True
  | i, e :: es => Operand m a j c i e ∧ Operands m a j c (i+1) es

theorem Operands.inputs (later : Preserved j k) {i : Nat} {es : List Expr}
    (ok : Operands model a j c i es) : HayateRustCalls.inputs model a (fetch k) c i es := by
  induction es generalizing i with
  | nil => exact trivial
  | cons e es ih =>
    obtain ⟨op,rest⟩ := ok
    have tail := ih rest
    cases e <;> simp only [Operand] at op <;> simp only [HayateRustCalls.inputs]
    case hole => exact tail
    case generator =>
      exact ⟨by rw [← op.1.stable later,← op.2.1.stable later]; exact op.2.2,tail⟩
    case zeroResult =>
      exact ⟨fun h => (op h).2.trans ((op h).1.stable later),tail⟩
    all_goals exact ⟨op.2.trans (op.1.stable later),tail⟩

theorem form {es : List Expr} {forms : List (List Expr)}
    (ins : es ∈ forms) (h : inputs model a (fetch k) c 0 es) :
    alternatives model a (fetch k) c forms := by
  induction forms with
  | nil => cases ins
  | cons e es ih =>
    cases es with
    | nil =>
      obtain rfl := List.mem_singleton.mp ins
      exact h
    | cons x xs =>
      simp only [alternatives]
      rcases List.mem_cons.mp ins with rfl|ins
      · exact .inl h
      · exact .inr (ih ins)

variable {m : Method} {ref : SiteRef}

def record (m : Method) (j : Journal α) (ref : SiteRef) (c : Call α) : Journal α :=
  fun i => if (m.sites ref.letter).once && i == ref.letter then some c.out else j i

structure Dispatch (m : Method) (model : Model α) (a : Call α)
    (j : Journal α) (ref : SiteRef) (c : Call α) : Prop where
  arguments : ∃ es, (m.sites ref.letter).operands[ref.form]? = some es ∧
    Operands model a j c 0 es
  equal : (m.sites ref.letter).equal = true → c.arg 0 = c.arg 1
  fresh : (m.sites ref.letter).once = true → j ref.letter = none

theorem Dispatch.preserves (d : Dispatch m model a j ref c) :
    Preserved j (record m j ref c) := by
  intro i v h
  unfold record
  split
  · next w =>
    obtain ⟨observed,e⟩ := Bool.and_eq_true_iff.mp w
    obtain rfl := beq_iff_eq.mp e
    rw [d.fresh observed] at h
    contradiction
  · exact h

theorem Dispatch.bound (d : Dispatch m model a j ref c)
    (later : Preserved (record m j ref c) k) :
    Bound model a (fetch k) (m.sites ref.letter) ref.letter c := by
  refine ⟨?_,?_,?_⟩
  · split
    · next yes =>
      have eq : record m j ref c ref.letter = some c.out := by simp [record,yes]
      simp only [fetch,later _ _ eq,Option.getD_some]
    · exact trivial
  · split
    · next yes => exact d.equal yes
    · exact trivial
  · obtain ⟨_,atSlot,actual⟩ := d.arguments
    exact form (List.mem_of_getElem? atSlot) (actual.inputs (d.preserves.trans later))

def evaluate (m : Model α) (a : Call α) (j : Journal α) (g : Guard) : Bool :=
  g.admits (value m a j g.expr).tag

abbrev Invoke (α S : Type) := Target → Call α → S → S → Prop

/-- Evaluation of the actual calls in block order. A failed callee may
return any state. Its caller must still reach a normal return in the
source semantics. -/
inductive Execute (m : Method) (model : Model α) (a : Call α) (invoke : Invoke α S) :
    Journal α → S → List (Tick (Span α S)) → S → Journal α → Prop
  | done (j x) : Execute m model a invoke j x [] x j
  | test {j x ts y k g}
      (ready : Ready model a j g.expr) (holds : evaluate model a j g = true)
      (tail : Execute m model a invoke j x ts y k) :
      Execute m model a invoke j x (.test g :: ts) y k
  | passed {j x t ts y k ref c}
      (args : Dispatch m model a j ref c)
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Execute m model a invoke (record m j ref c) t ts y k) :
      Execute m model a invoke j x (.call ref true ⟨c,x,t⟩ :: ts) y k
  | failed {j x t ts y k} (ref : SiteRef) (c : Call α)
      (tail : Execute m model a invoke j t ts y k) :
      Execute m model a invoke j x (.call ref false ⟨c,x,t⟩ :: ts) y k

variable {invoke : Invoke α S} {x y : S} {ts : List (Tick (Span α S))}

theorem Execute.preserved (h : Execute m model a invoke j x ts y k) : Preserved j k := by
  induction h with
  | done => exact Preserved.self _
  | passed d _ _ ih => exact d.preserves.trans ih
  | test _ _ _ ih | failed _ _ _ ih => exact ih

theorem Execute.guards (h : Execute m model a invoke j x ts y k) :
    Permitted (evaluate model a k) ts := by
  induction h with
  | done => intro _ hm; cases hm
  | test ready holds tail ih =>
    intro guard hg
    rcases List.mem_cons.mp hg with eq|hg
    · cases eq
      unfold evaluate at holds ⊢
      unfold value
      rw [← ready.stable tail.preserved]
      exact holds
    · exact ih _ hg
  | passed _ _ _ ih | failed _ _ _ ih =>
    intro guard hg
    rcases List.mem_cons.mp hg with eq|hg
    · cases eq
    · exact ih _ hg

theorem Execute.thread (h : Execute m model a invoke j x ts y k) :
    Across x (events ts) y := by
  induction h with
  | done => exact .nil _
  | test _ _ _ ih => exact ih
  | passed _ _ _ ih | failed _ _ _ ih => exact .cons _ _ _ ih

theorem Execute.calls (h : Execute m model a invoke j x ts y k) :
    ∀ e ∈ events ts, e.passed = true →
      Bound model a (fetch k) (m.sites e.letter) e.letter e.data.call ∧
      invoke (m.sites e.letter).target e.data.call e.data.start e.data.stop := by
  induction h with
  | done => intro _ hm; cases hm
  | test _ _ _ ih => exact ih
  | @passed j x t ts y k ref c d child tail ih =>
    intro e he yes
    change e ∈ (⟨ref.letter,true,⟨c,x,t⟩⟩ : Line α S) :: events ts at he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨d.bound tail.preserved,child⟩
    · exact ih e he yes
  | @failed j x t ts y k ref c tail ih =>
    intro e he yes
    change e ∈ (⟨ref.letter,false,⟨c,x,t⟩⟩ : Line α S) :: events ts at he
    rcases List.mem_cons.mp he with rfl|he
    · cases yes
    · exact ih e he yes

abbrev Program := Nat → Method

/-- An invocation starts with an empty result file. Its ordinary local
registers are unconstrained at entry. The recursion index is a bound
on stack depth, independent of loop lengths. Only primitive and kernel
semantics are supplied by the environment. -/
def Executes (prog : Program) (lib : Library) (model : Model α) (fx : Effects α S) :
    Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, x, y => model.primitive name a ∧ fx.leaf name a x y
  | depth+1, .body id, a, x, y =>
    model.primitive (lib id).name a ∧
    ∃ (r : Register) (ts : List (Tick (Span α S))) (k : Journal α),
      Walk (prog id) 1 r ts ∧
      Execute (prog id) model a (Executes prog lib model fx depth) (fun _ => none) x ts y k ∧
      fx.region (lib id) a x y (events ts)

def Normal (prog : Program) (lib : Library) (model : Model α) (fx : Effects α S) :
    Invoke α S :=
  fun fn c x y => ∃ depth, Executes prog lib model fx depth fn c x y

variable {prog : Program} {lib : Library} {fx : Effects α S} {fn : Target}

theorem Normal.run (compiled : ∀ i, Compiles (prog i) (lib i))
    (accepted : Normal prog lib model fx fn a x y) :
    Run lib model fx fn a x y := by
  obtain ⟨depth,h⟩ := accepted
  induction depth generalizing fn a x y with
  | zero => cases h
  | succ depth ih =>
    cases fn with
    | foreign name => exact .foreign h.1 h.2
    | body i =>
      obtain ⟨result,r,ts,k,path,evals,semantic⟩ := h
      have code := compiled i
      have valid : Accepts ((lib i).active model a (fetch k)) (events ts) := by
        rw [Body.active,← code.control,← code.tests]
        exact accepting ⟨a,x,x⟩ code.clean path evals.guards
      refine .frame (fetch k) (events ts) result semantic valid evals.thread ?_ ?_
      · intro e he yes
        rw [← code.table]
        exact (evals.calls _ he yes).1
      · intro e he yes
        rw [← code.table]
        exact ih (evals.calls _ he yes).2

end
end FormalProof4FHE.HasteBoots.HayateRustOperands
