module
public import FormalProof4FHE.HasteBoots.HayateRustFrozen
public import FormalProof4FHE.HasteBoots.HayateRustSafeReads

@[expose] public section
/-!
# Input observations on the bank of computed cells
-/
namespace FormalProof4FHE.HasteBoots.HayateRustValueReads

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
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
variable {r t : Register} {bb : Block} {dest : Destinations} {ents : Entries}
    {xs ys : Log α S} {ops : List Instruction}
/-- The input and result at a nested call are values. The caller's
    bank is unchanged during the call and is updated at the Rust
    destination instruction. -/
inductive Observe (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (bank : Bank α) :
    S → Log α S → S → Prop
  | done (x : _) : Observe p m model a invoke bank x [] x
  | test {x ts y g : _}
      (taken : g.admits
        (compute model a bank (.fields []) (p.probe g.src)).value.tag = true)
      (tail : Observe p m model a invoke bank x ts y) :
      Observe p m model a invoke bank x (.test g :: ts) y
  | passed {x t ts y ref c : _}
      (values : Supplies a c 0 ((readArgs p a ref).map (compute model a bank (.fields []))))
      (matched : (m.sites ref.letter).equal = true → c.arg 0 = c.arg 1)
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Observe p m model a invoke bank t ts y) :
      Observe p m model a invoke bank x (.call ref true ⟨c,x,t⟩ :: ts) y
  | failed {x t ts y : _} (ref : SiteRef) (c : Call α)
      (tail : Observe p m model a invoke bank t ts y) :
      Observe p m model a invoke bank x (.call ref false ⟨c,x,t⟩ :: ts) y

def result (xs : Log α S) : Value α :=
  match xs.getLast? with
  | some (.call _ true d) => d.call.out
  | _ => .fields []

def direct (prev : Value α) (xs : Log α S) : Instruction → Value α
  | .put .. => prev
  | _ => result xs

/-! ## Reconstruction of the symbolic journal -/

inductive Passage (p : HayateRustAssignments.Program) (m : Method) :
    Nat → Journal α → Log α S → Nat → Journal α → Prop
  | nil (bits j : _) : Passage p m bits j [] bits j
  | test {bits j g ts after l : _} (localOnly : simple (p.probe g.src) = true)
      (tail : Passage p m bits j ts after l) :
      Passage p m bits j (.test g :: ts) after l
  | call {bits j ref pass d ts after l : _} (safe : canWrite p m bits ref = true)
      (tail : Passage p m (push m bits ref.letter)
        (if pass then record m j ref d.call else j) ts after l) :
      Passage p m bits j (.call ref pass d :: ts) after l

theorem Observe.lift {other : Invoke α S}
    (h : Observe p m model a invoke bank x ts y)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (st : Stable model a bits j f bank)
    (leg : Passage p m bits j ts bits' l) :
    HayateRustSafeReads.Observe p m model a other f j x ts y l ∧
    Stable model a bits' l f bank := by
  induction h generalizing bits j with
  | done =>
    cases leg
    exact ⟨.done _ _,st⟩
  | test taken _ ih =>
    cases leg with
    | test localOnly tail =>
      rw [st.now,computed localOnly,actual] at taken
      obtain ⟨h,after⟩ := ih st tail
      exact ⟨.test taken h,after⟩
  | @passed x t ts y ref c values matched child _ ih =>
    cases leg with
    | call ok tail =>
      rw [st.now] at values
      obtain ⟨h,after⟩ := ih (st.call ok true c).1 tail
      exact ⟨.passed (HayateRustCells.arguments (Bool.and_eq_true_iff.mp ok).1 values)
        matched (forward child) h,after⟩
  | failed ref c _ ih =>
    cases leg with
    | call ok tail =>
      obtain ⟨h,after⟩ := ih (st.call ok false c).1 tail
      exact ⟨.failed ref c h,after⟩
theorem Passage.append {middle : Nat} {k : Journal α}
    (left : Passage p m bits j xs middle k) (right : Passage p m middle k ys bits' l) :
    Passage p m bits j (xs ++ ys) bits' l := by
  induction left with
  | nil => exact right
  | test ok _ ih => exact .test ok (ih right)
  | call ok _ ih => exact .call ok (ih right)

theorem Passage.workers {worker : Option SiteRef}
    (step : Workers worker xs) (ok : repeated p m worker = true) :
    Passage p m bits j xs bits j := by
  cases step with
  | none => exact .nil _ _
  | callbacks ref vs =>
    obtain ⟨okArgs,off⟩ := Bool.and_eq_true_iff.mp ok
    have no : (m.sites ref.letter).once = false := by simpa only [Bool.not_eq_true'] using off
    induction vs with
    | nil => exact .nil _ _
    | cons v vs ih =>
      apply Passage.call (by simp [canWrite,okArgs,no])
      have eq : record m j ref v.call = j := by funext; simp [record,no]
      simpa only [visits,eq,push,no,Bool.false_eq_true,↓reduceIte] using ih

theorem instruction (step : Step op r xs t) (ok : safe p m bits op = true)
    (st : Stable model a bits j f bank)
    (prev : Immediate bits j slot returned) :
    ∃ k, Passage p m bits j xs (advance m bits op) k ∧
      Immediate (advance m bits op) k (destination m slot op) (direct returned xs op) ∧
      Immediate (advance m bits op) k (pending m op) (result xs) := by
  cases step with
  | put => exact ⟨j,.nil _ _,prev,immediate_none⟩
  | unwrap => exact ⟨j,.nil _ _,immediate_none,immediate_none⟩
  | visit r ref d =>
    refine ⟨record m j ref d.call,.call ok (.nil _ _),immediate_none,?_⟩
    exact (st.call ok true d.call).2
  | invoke r ref d n how x work =>
    obtain ⟨main,rep⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨if how.accept n then record m j ref x.call else j,?_,?_,immediate_none⟩
    · exact (Passage.workers work rep).append (.call main (.nil _ _))
    · simp only [direct,result,List.getLast?_concat]
      have ret := (st.call main (how.accept n) x.call).2
      cases h : how.accept n <;> rw [h] at ret <;> exact ret
theorem Passage.tests {gs : List Guard}
    (ok : ∀ g ∈ gs, simple (p.probe g.src) = true) :
    Passage (α := α) (S := S) p m bits j (gs.map Tick.test) bits j := by
  induction gs with
  | nil => exact .nil _ _
  | cons g gs ih =>
    exact .test (ok _ List.mem_cons_self) (ih (fun g mem => ok g (List.mem_cons_of_mem _ mem)))

theorem jump (term : Exit m bb r dest xs dst)
    (checksOk : m.tests.all (fun g => simple (p.probe g.src)) = true)
    (ok : finish p m ents bits dest = true) (j : Journal α) :
    ∃ b k, Passage p m bits j xs b k ∧ (dst ≠ 0 → subset b (ents dst) = true) := by
  have hop : ∀ {b}, HayateRustSnapshots.next ents b dst = true →
      dst ≠ 0 → subset b (ents dst) = true := by
    intro b h neq
    simpa [HayateRustSnapshots.next,neq] using h
  cases term with
  | goto d => exact ⟨bits,j,.nil _ _,hop ok⟩
  | @branch arms arm v mem taken =>
    have legal := List.all_eq_true.mp ok _ mem
    have test : Passage (S := S) p m bits j ((checks m bb arm.dst).map Tick.test) bits j :=
      Passage.tests (fun g hg => List.all_eq_true.mp checksOk g (List.mem_filter.mp hg).1)
    cases eq : arm.marker with
    | none =>
      rw [eq] at legal
      exact ⟨bits,j,test.append (.nil _ _),hop legal⟩
    | some ref =>
      rw [eq] at legal
      obtain ⟨can,after⟩ := Bool.and_eq_true_iff.mp legal
      exact ⟨_,_,test.append (.call can (.nil _ _)),hop after⟩
end
end FormalProof4FHE.HasteBoots.HayateRustValueReads
