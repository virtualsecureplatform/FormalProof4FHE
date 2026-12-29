module
public import FormalProof4FHE.HasteBoots.HayateRustSupply

@[expose] public section
/-!
# Evaluate normal ULLBC exits from the observed registers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLeave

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

def select (n : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (x,y) :: ts => if n = x then some y else select n ts

theorem selected (n : Nat) (ts : List (Nat × Nat)) :
    match select n ts with
    | some j => (n,j) ∈ ts
    | none => n ∉ ts.map Prod.fst := by
  induction ts with
  | nil => simp [select]
  | cons a ts ih =>
    obtain ⟨u,v⟩ := a
    rw [select]
    by_cases ne : n = u
    · rw [ite_eq_left ne]; subst u; exact List.mem_cons_self
    · rw [ite_eq_right ne]
      cases h : select n ts with
      | none =>
        rw [h] at ih
        exact List.not_mem_cons_of_ne_of_not_mem ne ih
      | some j =>
        rw [h] at ih
        exact List.mem_cons_of_mem _ ih

def leave (q : Context α) (bank : Bank α) (checked : Bool) (r : Register)
    (x : S) (o : Offer α S) : Terminator → Option (Nat × Log α S × S)
  | .abort => none
  | .ret _ => if checked = true → r 0 = 0 then some (0,[],x) else none
  | .jump j | .drop j | .assertOk j | .invoke _ _ j => some (j+1,[],x)
  | .bool d u v hook =>
    if r d = 0 then match hook with
      | none => some (v+1,[],x)
      | some ref => do
        let data ← q.issue bank ref x o
        return (v+1,[.call ref true data],data.stop)
    else some (u+1,[],x)
  | .switchInt d table other =>
    some ((select (r d) table).getD other + 1,[],x)

theorem left (gp : HayateRustMarshal.Respects g q.pow)
    (h : leave q bank checked r x o term = some (dst,ts,y))
    (entered : Children m invoke ts) :
    Jump checked r term ts dst ∧ Calls g q.p m q.model q.a invoke bank x ts y := by
  cases term <;> simp only [leave] at h
  · cases h
  · split at h
    · rename_i returned
      cases h; exact ⟨.ret _ returned,.done _⟩
    · cases h
  · cases h; exact ⟨.jump _,.done _⟩
  · cases h; exact ⟨.drop _,.done _⟩
  · cases h; exact ⟨.assertOk _,.done _⟩
  · cases h; exact ⟨.invoke _ _ _,.done _⟩
  · rename_i d u v hook
    split at h
    · rename_i nope
      cases hook with
      | none =>
        cases h
        exact ⟨.no d u v none ⟨o.raw,x,x⟩ nope,.done _⟩
      | some ref =>
        obtain ⟨v',made,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact ⟨.no d u v (some ref) v' nope,HayateRustSupply.issued gp made entered⟩
    · rename_i yes
      cases h; exact ⟨.yes _ _ _ _ yes,.done _⟩
  · rename_i d table other
    have valid := selected (r d) table
    cases e : select (r d) table <;> rw [e] at h valid <;> cases h
    · exact ⟨.fallback _ _ _ valid,.done _⟩
    · exact ⟨.found _ _ _ _ valid,.done _⟩
end
end FormalProof4FHE.HasteBoots.HayateRustLeave
