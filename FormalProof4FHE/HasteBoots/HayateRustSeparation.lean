module
public import FormalProof4FHE.HasteBoots.HayateRustImports

@[expose] public section
/-!
# Separating foreign operations from verifier frames in normal runs
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSeparation

open HayateRustMir HayateRustCalls HayateRustRun HayateRustSource HayateRustIdentity
open HayateRustOperands HayateRustAvailable HayateRustLocalSteps HayateRustLocals
open HayateRustImports HayateRustFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {fx other : Effects α S}
    {fn : Target} {a : Call α} {x y : S} {m : Method}
    {q : Equations} {ts : Log α S} {j k : Journal α}
    {u v : Invoke α S} {id : Nat} {depth : Nat}
theorem split (i : Nat) :
    foreignNames.contains (library i).name = false ∧ leafOnly (library i).name = false := by
  have mem : (library i).name ∈ names := by
    rw [indexed i]
    exact List.mem_ofFn.mpr ⟨canon i,rfl⟩
  have h := List.all_eq_true.mp HayateRustImports.separate _ mem
  simpa only [Bool.and_eq_true,Bool.not_eq_true'] using h

theorem unlinked {n : String} (h : covered (.foreign n) = true) :
    ¬ ∃ i, (library i).name = n := by
  rintro ⟨i,rfl⟩
  exact Bool.false_ne_true ((split i).1.symm.trans h)

variable {body : Body} {ps : Plan}

theorem peel {p : Stage} (h : safe body (p::ps) = true) :
    (p.loop.all (inspected body) = true ∧ p.must.all (inspected body) = true) ∧
      safe body ps = true := by
  simpa only [safe,List.all_cons,Bool.and_eq_true] using h

theorem each {A : Type} {events : List (Event A)}
    (h : Follows ps events) (check : safe body ps = true) :
    ∀ e ∈ events, inspected body e.letter = true := by
  induction h with
  | nil => simp
  | repeatCall _ mem _ ih =>
    have chk := (peel check).1.1
    intro e he
    rcases List.mem_cons.mp he with rfl|rest
    · exact List.all_eq_true.mp chk _ mem
    exact ih check _ rest
  | advance _ mem _ ih =>
    have chk := (peel check).1.2
    intro e he
    rcases List.mem_cons.mp he with rfl|rest
    · exact List.all_eq_true.mp chk _ mem
    exact ih (peel check).2 _ rest
theorem restrict (pass : ∀ {fn c x y}, covered fn = true → u fn c x y → v fn c x y)
    (h : Perform q m model a u j x ts y k)
    (good : ∀ e ∈ events ts, covered (m.sites e.letter).target = true) :
    Perform q m model a v j x ts y k := by
  induction h with
  | done => exact .done _ _
  | test test _ ih => exact .test test (ih good)
  | passed read same call _ ih =>
    exact .passed read same (pass (good _ List.mem_cons_self) call)
      (ih fun e he => good e (List.mem_cons_of_mem _ he))
  | failed ref c _ ih =>
    exact .failed ref c (ih fun e he => good e (List.mem_cons_of_mem _ he))

theorem sequence (a : Call α) (x : S) {i : Nat} {r : Register} (path : Walk (methods i) 1 r ts) :
    ∀ e ∈ events ts, covered ((methods i).sites e.letter).target = true := by
  have link := compiled_methods i
  have ctrl := HayateRustSimulation.accepting (onGuard := fun _ => true)
    ⟨a,x,x⟩ link.clean path (fun _ _ => rfl)
  have order : Follows (library i).plan (events ts) := by
    apply (library i).certified
    rw [← link.control]
    exact accepts_widen (fun _ hm => (List.mem_filter.mp hm).1) ctrl
  have safe' : safe (library i) (library i).plan = true := by
    rw [indexed i]
    exact checked _
  rw [link.table]
  exact each order safe'

def separated (fx : Effects α S) : Effects α S where
  region f c x y es := leafOnly f.name = false ∧ fx.region f c x y es
  leaf n c x y := (¬ ∃ i, (library i).name = n) ∧ fx.leaf n c x y

theorem checked_calls (root : covered fn = true)
    (h : HayateRustControl.Accepts model fx fn a x y) :
    HayateRustControl.Accepts model (separated fx) fn a x y := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing fn a x y with
  | zero => cases h
  | succ depth ih =>
    cases fn with
    | foreign name => exact ⟨h.1,unlinked root,h.2⟩
    | body i =>
      obtain ⟨result,r,ts,k,path,read,semantic⟩ := h
      exact ⟨result,r,ts,k,path,restrict (fun g h => ih g h) read
        (sequence a x path),(split i).2,semantic⟩
end
end FormalProof4FHE.HasteBoots.HayateRustSeparation
