module
public import FormalProof4FHE.HasteBoots.HayateRustSwitches
public import FormalProof4FHE.HasteBoots.HayateRustValueReads

@[expose] public section
/-!
# Agreement between the Rust discriminant registers and stored values
-/
namespace FormalProof4FHE.HasteBoots.HayateRustControlValues

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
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
def read (model : Model α) (a : Call α) (bank : Bank α) (v : Term) :=
  (compute model a bank (.fields []) v).value.tag

/-- What the switch destination contains immediately following a Rust
    assignment. A failed negative comparison need not supply a payload. -/
def produced (model : Model α) (a : Call α) (before : Bank α) (n : Nat)
    (dest : Cell α) : Producer → Prop
  | .tag => n = dest.value.tag
  | .boolean => n = (dest.value.tag == 1).toNat
  | .negative => n = 0 → dest.value = .flag false
  | .copyPresence => n = ((dest.unary .liftFlag).value.tag == 1).toNat
  | .compare src z => n = (read model a before src == z).toNat

def Capture (model : Model α) (a : Call α) (op : Instruction) (tag : Option Producer)
    (old new : Bank α) (t : Register) : Prop :=
  match output op,tag with
  | some d,some src => produced model a old (t d) ((new d).getD .hole) src
  | _,_ => True

def Rule.matchesTag (raw v : Nat) : Rule → Prop
  | .tag => raw = v
  | .compare n => raw = (v == n).toNat
  | .negative => raw = 0 → v ≠ 1

def Holds (model : Model α) (a : Call α) (r : Register) (bank : Bank α) : Option Fact → Prop
  | none => True
  | some t => Rule.matchesTag (r t.slot) (read model a bank t.subject) t.rule

theorem Holds.weaken {other : Option Fact}
    (h : Holds model a r bank old) (eq : agrees old other = true) :
    Holds model a r bank other := by
  cases other with
  | none => trivial
  | some o =>
    rw [of_decide_eq_true eq] at h
    exact h

theorem unchanged {bank' : Bank α} {v : Term}
    (same : ∀ j ∈ dependencies v, bank' j = bank j) :
    compute model a bank' returned v = compute model a bank returned v := by
  induction v <;> try rfl
  case reg i => rw [compute,same _ List.mem_cons_self,compute]
  case field i x ih | less x i ih | unary i x ih => rw [compute,ih same,compute]
  case binary op x y ix iy =>
    rw [compute,ix (fun j mem => same j (List.mem_append_left _ mem)),
      iy (fun j mem => same j (List.mem_append_right _ mem)),compute]

theorem away (out : output op = some d) (diff : i ≠ d) :
    assign model a op w bank returned i = bank i := by
  simp only [assign,out,ite_eq_right diff]

theorem retained {v : Term} (out : output op = some d)
    (diff : d ∉ dependencies v) :
    read model a (assign model a op w bank returned) v = read model a bank v := by
  unfold read
  rw [unchanged (bank := bank) (fun i hi => away out (by rintro rfl; exact diff hi))]

theorem same (step : Step op r xs t) (diff : output op ≠ some i) : t i = r i := by
  cases step <;> simp_all only [output,HayateRustMir.set,ne_eq,Option.some.injEq]
  all_goals exact ite_eq_right (Ne.symm diff)

theorem Holds.propagate
    (step : Step op r xs t) (out : output op = some d)
    (h : Holds model a r bank old) :
    Holds model a t (assign model a op w bank returned) (survives d old) := by
  cases old with
  | none => trivial
  | some o =>
    rw [survives]
    split
    · trivial
    next bad =>
      rw [Holds,retained out (not_or.mp bad).2,same step (by simpa only
        [out,ne_eq,Option.some.injEq] using (not_or.mp bad).1)]
      exact h
theorem Holds.step (step : Step op r xs t)
    (observed : Capture model a op tag bank (assign model a op w bank returned) t)
    (h : Holds model a r bank old) :
    Holds model a t (assign model a op w bank returned) (after op tag old) := by
  rw [after]
  cases out : output op with
  | none =>
    have eq : t = r := funext fun i => same step (by simp [out])
    rw [eq,assign,out]
    exact h
  | some d =>
    cases tag with
    | none => exact Holds.propagate step out h
    | some src =>
      unfold Capture at observed
      rw [out] at observed
      change produced model a bank (t d) _ src at observed
      cases src with
      | tag | boolean => exact observed
      | negative =>
        change t d = 0 → ((assign model a op w bank returned d).getD .hole).value.tag ≠ 1
        intro hn
        rw [observed hn]
        exact Nat.zero_ne_one
      | copyPresence => exact observed
      | compare v z =>
        dsimp only
        split
        · trivial
        next ok =>
          change t d = (read model a (assign model a op w bank returned) v == z).toNat
          rw [retained out ok]
          exact observed
theorem Holds.select {arm : Arm} {g : Guard} (h : Holds model a r bank old)
    (taken : arm.allows r) (checked : reflects p arm g old = true) :
    g.admits (read model a bank (p.probe g.src)) = true := by
  cases old with
  | none => cases checked
  | some o =>
    rw [reflects] at checked
    obtain ⟨first,rule⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨eq,slot⟩ := Bool.and_eq_true_iff.mp first
    rw [Guard.admits,of_decide_eq_true eq,beq_iff_eq]
    rw [Arm.allows,beq_iff_eq.mp slot] at taken
    rw [Holds] at h
    cases hr : o.rule <;> rw [hr] at h rule
    case tag =>
      obtain ⟨tags,sign⟩ := Bool.and_eq_true_iff.mp rule
      rw [beq_iff_eq.mp tags,beq_iff_eq.mp sign,← (show r o.slot = _ from h)]
      exact taken
    case compare n =>
      simp only [Bool.and_eq_true,beq_iff_eq] at rule
      rw [Rule.matchesTag] at h
      rw [rule.1.2,rule.2,← taken,rule.1.1,h]
      simp only [List.contains_cons,List.contains_nil,Bool.or_false]
      cases h : (read model a bank o.subject == n) <;>
        simp [beq_iff_eq,beq_eq_false_iff_ne] at h ⊢ <;> simp [h,Ne.symm,eq_comm]
    case negative =>
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at rule
      have zero : r o.slot = 0 := by simpa [rule.1.1.1,rule.2] using taken
      have ne := h zero
      simp [rule.1.1.2,rule.1.2,ne]

theorem Holds.exit {status : Certificate}
    (h : Holds model a r bank old)
    (term : Exit m bb r dest xs dst)
    (ok : sound p m status bb old dest = true)
    (post : (status.status dst).holds r) :
    Holds model a r bank (status.known dst) ∧
      (∀ g, Tick.test g ∈ xs → g.admits (read model a bank (p.probe g.src)) = true) := by
  cases term with
  | goto d => exact ⟨h.weaken ok,by intro g hg; cases hg⟩
  | @branch arms arm v mem takes =>
    obtain ⟨next,conditions⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
    refine ⟨h.weaken next,?_⟩
    intro g hg
    rcases Bool.or_eq_true_iff.mp conditions with dead|conditions
    · rw [beq_iff_eq.mp dead] at post
      cases post
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨g',mem,eq⟩ := List.mem_map.mp hg
      cases eq
      exact h.select takes (List.all_eq_true.mp conditions _ mem)
    · cases e : arm.marker <;> simp [e,markers] at hg
end
end FormalProof4FHE.HasteBoots.HayateRustControlValues
