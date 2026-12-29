module
public import FormalProof4FHE.HasteBoots.HayateRustInitialization
public import FormalProof4FHE.HasteBoots.HayateRustRegisterReads

@[expose] public section
/-!
# All dependencies of a requested argument exist
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSafeReads

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustBranches
open HayateRustLocalSteps (Perform)
open HayateRustDefined HayateRustInitialization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {r t : Register} {d i bits rest : Nat} {v : Option Term}
    {op : Instruction} {D : Type} {xs : List (Tick D)}
variable {bb : Block} {dest : Destinations} {ents : Entries}
def safeTick (p : HayateRustAssignments.Program) (a : Call α) (f : Locals) :
    Tick D → Prop
  | .test g => initialized f (p.probe g.src)
  | .call ref _ _ => ∀ e ∈ readArgs p a ref, initialized f e

def Safe (p : HayateRustAssignments.Program) (a : Call α) (f : Locals)
    (xs : List (Tick D)) := ∀ u ∈ xs, safeTick p a f u

theorem Safe.append {ys : List (Tick D)} (one : Safe p a f xs) (two : Safe p a f ys) :
    Safe p a f (xs ++ ys) :=
  fun u hu => (List.mem_append.mp hu).elim (one u) (two u)

theorem Safe.tail {u : Tick D} (one : Safe p a f (u :: xs)) : Safe p a f xs :=
  fun e he => one e (List.mem_cons_of_mem _ he)

theorem workers {other : Option SiteRef} (has : Has m r f bits)
    (observed : k.allow pc (k.split.active model a (fetch j)) = true)
    (ready : readsOptional p k pc bits other = true)
    (step : Workers other xs) : Safe p a f xs := by
  intro u hu
  cases step with
  | none => cases hu
  | callbacks ref _ =>
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hu
    exact reads (ref := ref) (ret := false) has ready observed (fun bad => by cases bad)

theorem instruction {result : Bool} (has : Has m r f bits)
    (observed : k.allow pc (k.split.active model a (fetch j)) = true)
    (ready : observers p k pc bits result op = true)
    (proof : Step op r xs t)
    (returning : result = true → m.checked = true → t 0 = 0) : Safe p a f xs := by
  cases proof with
  | put | unwrap => intro u hu;cases hu
  | visit _ ref _ =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact reads (ref := ref) (ret := result) has ready observed returning
  | invoke _ ref _ _ _ _ work =>
    obtain ⟨main,rest⟩ := Bool.and_eq_true_iff.mp ready
    apply Safe.append (workers has observed rest work)
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact reads has main observed (fun bad => by cases bad)

theorem exit {dest : Destinations} (has : Has m r f bits)
    (observed : k.allow (bb.number+1) (k.split.active model a (fetch j)) = true)
    (ok : out p k m ents bb bits dest = true)
    (term : Exit m bb r dest xs dst) :
    Safe p a f xs ∧ Has m r f (ents dst) := by
  cases term with
  | goto target =>
    exact ⟨fun _ h => (by cases h),restrict has (beq_iff_eq.mp ok)⟩
  | @branch arms arm x mem taken =>
    obtain ⟨check,maybe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
    obtain ⟨sub,valid⟩ := Bool.and_eq_true_iff.mp check
    refine ⟨Safe.append ?_ ?_,restrict has (beq_iff_eq.mp sub)⟩
    · intro v hv
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
      exact initialized_at has (List.all_eq_true.mp valid g hg) (fun bad => by cases bad)
    · cases eq : arm.marker with
      | none => intro e he;cases he
      | some ref =>
        rw [eq] at maybe
        intro e he
        obtain rfl := List.mem_singleton.mp he
        exact reads (ref := ref) (ret := false) has maybe observed (fun bad => by cases bad)
/-- Execute the arguments before this instruction overwrites its
    destination. Unobserved operands remain unrestricted. -/
inductive Observe (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (f : Locals) :
    Journal α → S → Log α S → S → Journal α → Prop
  | done (j x : _) : Observe p m model a invoke f j x [] x j
  | test {j x ts y l g : _}
      (taken : g.admits
        (eval model a (fetch j) (resolve (visible f) (p.probe g.src))).tag = true)
      (tail : Observe p m model a invoke f j x ts y l) :
      Observe p m model a invoke f j x (.test g :: ts) y l
  | passed {j x t ts y l ref c : _}
      (values : HayateRustCalls.inputs model a (fetch j) c 0
        ((readArgs p a ref).map (resolve (visible f))))
      (matched : (m.sites ref.letter).equal = true → c.arg 0 = c.arg 1)
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Observe p m model a invoke f (record m j ref c) t ts y l) :
      Observe p m model a invoke f j x (.call ref true ⟨c,x,t⟩ :: ts) y l
  | failed {j x t ts y l : _} (ref : SiteRef) (c : Call α)
      (tail : Observe p m model a invoke f j t ts y l) :
      Observe p m model a invoke f j x (.call ref false ⟨c,x,t⟩ :: ts) y l

theorem Observe.checked (h : Observe p m model a invoke f j x ts y l)
    (safe : Safe p a f ts) :
    HayateRustRegisterReads.Observe p m model a invoke f j x ts y l := by
  induction h with
  | done => exact .done _ _
  | test taken _ ih =>
    exact .test ⟨safe _ List.mem_cons_self,taken⟩ (ih safe.tail)
  | passed values matched child _ ih =>
    exact .passed ⟨safe _ List.mem_cons_self,values⟩ matched child (ih safe.tail)
  | failed ref c _ ih => exact .failed ref c (ih safe.tail)
end
end FormalProof4FHE.HasteBoots.HayateRustSafeReads
