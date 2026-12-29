module
public import FormalProof4FHE.HasteBoots.HayateRustCallLists
public import FormalProof4FHE.HasteBoots.HayateRustAddresses

@[expose] public section
/-!
# Reconstruct instruction and terminator inputs without providing any destination
-/
namespace FormalProof4FHE.HasteBoots.HayateRustStepChoices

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
open HayateRustSupply
open HayateRustLeave
open HayateRustOffers (Complete)
open HayateRustCallLists HayateRustOperate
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
variable {q : Context α} {pick : Choice α S} {o : Offer α S} {checked : Bool}
    {term : Terminator} {z : S}
open HayateRustInstructions (OperandRule general)
variable {g : OperandRule α}

/-- Restore the untracked data of a single step. Calling a method
uses the operands and result observed in its own frame. -/
theorem select_step (gp : Complete g q.pow)
    (step : Advance shape q.model q.a bank w tag r op ts t)
    (cs : Calls g q.p m q.model q.a invoke bank x ts y) (good : Successful ts) :
    ∃ u, execute q shape bank w tag r x u op = some (t,ts,y) := by
  cases step with
  | put d n v => cases cs; exact ⟨⟨n,false,⟨q.a,x⟩,[]⟩,rfl⟩
  | unwrap j ok =>
    cases cs
    exact ⟨⟨0,false,⟨q.a,x⟩,[]⟩,by rw [execute,ite_eq_left ok]⟩
  | visit ref v =>
    obtain ⟨o,eq,rfl⟩ := one gp cs
    exact ⟨⟨0,false,o,[]⟩,by simp [execute,eq]⟩
  | @invoke work pre ref d err how v calls =>
    unfold HayateRustOutcomes.issued at cs good ⊢
    obtain ⟨z,before,after⟩ := divide cs
    obtain ⟨os,workDone⟩ := schedule gp calls before
    have passed :
        how.accept (outcome q.model q.a bank w tag err v.call how) = true := by
      cases eq : how.accept (outcome q.model q.a bank w tag err v.call how) with
      | true => rfl
      | false =>
        rw [eq] at good
        exact (good.parts.2 ref v List.mem_cons_self).elim
    rw [passed] at after
    obtain ⟨o,eq,rfl⟩ := one gp after
    exact ⟨⟨0,err,o,os⟩,by simp [execute,workDone,eq,HayateRustOutcomes.issued]⟩

theorem select_jump (gp : Complete g q.pow) (unique : HayateRustAddresses.distinct term = true)
    (endOp : Jump checked r term ts dst)
    (cs : Calls g q.p m q.model q.a invoke bank x ts y) :
    ∃ o, leave q bank checked r x o term = some (dst,ts,y) := by
  cases endOp with
  | ret hook pass =>
    cases cs
    exact ⟨⟨q.a,x⟩,ite_eq_left pass⟩
  | jump | drop | assertOk | invoke => cases cs; exact ⟨⟨q.a,x⟩,rfl⟩
  | yes _ _ _ _ positive => cases cs; exact ⟨⟨q.a,x⟩,ite_eq_right positive⟩
  | no d u l hook v eq =>
    cases hook with
    | none => cases cs; exact ⟨⟨q.a,x⟩,ite_eq_left eq⟩
    | some ref =>
      obtain ⟨o,made,rfl⟩ := one gp cs
      exact ⟨o,by simp [leave,eq,made,markers]⟩
  | found d table other target hit =>
    cases cs
    have key : (table.map Prod.fst).Nodup := of_decide_eq_true unique
    exact ⟨⟨q.a,x⟩,by simp [leave,HayateRustAddresses.lookup key hit]⟩
  | fallback d table other miss =>
    cases cs
    exact ⟨⟨q.a,x⟩,by simp [leave,HayateRustAddresses.missing miss]⟩
end
end FormalProof4FHE.HasteBoots.HayateRustStepChoices
