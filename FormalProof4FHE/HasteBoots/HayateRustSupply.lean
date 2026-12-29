module
public import FormalProof4FHE.HasteBoots.HayateRustMarshal

@[expose] public section
/-!
# Thread computed Rust arguments and callback results through a frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSupply

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open HayateRustRegisterView
open HayateRustProjectTags
open HayateRustOutcomes HayateRustJumps
open HayateRustInstructions HayateRustMachinePath
open HayateRustMarshal (Powers Faithful)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
variable {r t : Register} {bb : Block} {dest : Destinations}
    {xs ys : Log α S} {ops : List Instruction}
variable {code : MethodCode} {k : Certificate} {tag : Option Producer}
    {old : Option Fact} {d i : Nat}
variable {shape : Views} {rhs : Rhs} {n₀ : Nat}
variable {how : Poll} {failed : Bool} {worker : Option SiteRef} {v : Span α S}
variable {cmp : HayateRustComparators.Operations α}
variable {pow : Powers α}
open HayateRustInstructions (OperandRule general)
variable {g : OperandRule α}

/-- Unknown results, erased arguments and the continuation after a
nested invocation are inputs to the simulation. The start state is
passed from the previous call, including for parallel callbacks. -/
structure Offer (α S : Type) where
  raw : Call α
  stop : S

structure Context (α : Type) where
  pow : Powers α
  p : HayateRustAssignments.Program
  model : Model α
  a : Call α

def Context.issue (q : Context α) (bank : Bank α) (ref : SiteRef) (x : S)
    (o : Offer α S) : Option (Span α S) :=
  (HayateRustMarshal.prepare q.pow q.p q.model q.a bank ref o.raw).map fun c =>
    ⟨c,x,o.stop⟩

def Children (m : Method) (invoke : Invoke α S) (ts : Log α S) :=
  ∀ ref v, Tick.call ref true v ∈ ts →
    invoke (m.sites ref.letter).target v.call v.start v.stop

theorem Children.split (h : Children m invoke (xs ++ ys)) :
    Children m invoke xs ∧ Children m invoke ys :=
  ⟨fun ref v mem => h ref v (List.mem_append_left _ mem),
   fun ref v mem => h ref v (List.mem_append_right _ mem)⟩

theorem join {z : S}
    (u : Calls g p m model a invoke bank x xs y)
    (v : Calls g p m model a invoke bank y ys z) :
    Calls g p m model a invoke bank x (xs ++ ys) z := by
  induction u with
  | done => exact v
  | passed ready child _ ih => exact .passed ready child (ih v)
  | failed ref c _ ih => exact .failed ref c (ih v)

variable {q : Context α} {o : Offer α S} {flag : Bool}

theorem issued (gp : HayateRustMarshal.Respects g q.pow) (h : q.issue bank ref x o = some v)
    (entered : Children m invoke [.call ref flag v]) :
    Calls g q.p m q.model q.a invoke bank x [.call ref flag v] v.stop := by
  obtain ⟨c,filled,rfl⟩ := Option.map_eq_some_iff.mp h
  cases flag
  · exact .failed ref c (.done _)
  · exact .passed (HayateRustMarshal.prepared gp filled)
      (entered ref _ List.mem_cons_self) (.done _)

def callbacks (q : Context α) (bank : Bank α) (ref : SiteRef) :
    S → List (Offer α S) → Option (List (Span α S) × S)
  | x,[] => some ([],x)
  | x,o :: os => do
    let v ← q.issue bank ref x o
    let (vs,y) ← callbacks q bank ref v.stop os
    return (v :: vs,y)

variable {os : List (Offer α S)} {vs : List (Span α S)}

theorem called (gp : HayateRustMarshal.Respects g q.pow) (h : callbacks q bank ref x os = some (vs,y))
    (entered : Children m invoke (visits ref vs)) :
    Calls g q.p m q.model q.a invoke bank x (visits ref vs) y := by
  induction os generalizing vs x with
  | nil => rw [callbacks] at h; cases h; exact .done _
  | cons o os ih =>
    rw [callbacks] at h
    obtain ⟨v,made,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ws,z⟩,remaining,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have split : Children m invoke ([.call ref true v] ++ visits ref ws) := entered
    exact join (issued gp made split.split.1) (ih remaining split.split.2)
def jobs (q : Context α) (bank : Bank α) (work : Option SiteRef) (x : S)
    (os : List (Offer α S)) : Option (Log α S × S) :=
  match work with
  | none => some ([],x)
  | some j => (callbacks q bank j x os).map fun (vs,y) => (visits j vs,y)

theorem scheduled (gp : HayateRustMarshal.Respects g q.pow) (h : jobs q bank worker x os = some (xs,y))
    (entered : Children m invoke xs) :
    Workers worker xs ∧ Calls g q.p m q.model q.a invoke bank x xs y := by
  unfold jobs at h
  split at h
  · cases h; exact ⟨.none,.done _⟩
  · obtain ⟨⟨vs,z⟩,hit,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨.callbacks _ vs,called gp hit entered⟩

/-- A result not read by this instruction may be arbitrary. -/
structure Choice (α S : Type) where
  word : Nat
  err : Bool
  target : Offer α S
  work : List (Offer α S)

def execute (q : Context α) (shape : Views) (bank : Bank α)
    (w : Option Term) (tag : Option Producer) (r : Register)
    (x : S) (pick : Choice α S) : Instruction → Option (Register × Log α S × S)
  | .put d v =>
      some (nextTag q.model q.a bank r shape d tag pick.word v,[],x)
  | .unwrap i => if tags shape bank r i = 0 then some (r,[],x) else none
  | .visit ref => do
    let v ← q.issue bank ref x pick.target
    return (r,[.call ref true v],v.stop)
  | .invoke ref d how worker => do
    let (xs,y) ← jobs q bank worker x pick.work
    let v ← q.issue bank ref y pick.target
    let n := outcome q.model q.a bank w tag pick.err v.call how
    return (HayateRustMir.set r d n,HayateRustOutcomes.issued how n ref v xs,v.stop)

theorem executed {pick : Choice α S} (gp : HayateRustMarshal.Respects g q.pow)
    (h : execute q shape bank w tag r x pick op = some (t,ts,y))
    (entered : Children m invoke ts) :
    Advance shape q.model q.a bank w tag r op ts t ∧
    Calls g q.p m q.model q.a invoke bank x ts y := by
  cases op <;> rw [execute] at h
  · cases h; exact ⟨.put _ _ _,.done _⟩
  · split at h
    · rename_i ready
      cases h; exact ⟨.unwrap _ ready,.done _⟩
    · cases h
  · obtain ⟨v,made,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨.visit _ v,issued gp made entered⟩
  · obtain ⟨⟨ws,z⟩,work,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,made,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨legal,pre⟩ := scheduled gp work entered.split.1
    exact ⟨.invoke _ _ pick.err _ v legal,join pre (issued gp made entered.split.2)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustSupply
