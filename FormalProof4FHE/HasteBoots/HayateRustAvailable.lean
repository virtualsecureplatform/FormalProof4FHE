module
public import FormalProof4FHE.HasteBoots.HayateRustDataFlow

@[expose] public section
/-!
# Soundness of the return-slot certificates

Availability and single assignment follow from the path. The two tests
on argument six are the only facts about input data needed for this
analysis, and follow from the same branch observations as the execution.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAvailable
open HayateRustMir HayateRustSimulation HayateRustCalls HayateRustFlow
open HayateRustRun HayateRustOperands HayateRustDataFlow

noncomputable section
variable {α S : Type} {a : Call α} {model : Model α} {m : Method} {mode : Mode}
    {j : Journal α} {mask possible : Nat}

def Needed (model : Model α) (a : Call α) (j : Journal α) : Expr → Prop
  | .zeroResult e => a.arg 6 = .word 0 → Ready model a j e
  | e => Ready model a j e

theorem read (loaded : Loaded mask j) (fits : mode.holds a) {e : Expr}
    (ok : required mode mask e = true) : Needed model a j e := by
  cases e <;> simp only [required,Needed] at ok ⊢
  case zeroResult =>
    intro zero
    rcases Bool.or_eq_true_iff.mp ok with yes|ok
    · unfold Mode.alwaysEnabled at yes
      split at yes
      · rw [Mode.holds,zero] at fits; cases fits
      · contradiction
    · exact exists_result loaded fits ok
  all_goals exact exists_result loaded fits ok

def Valid (p : Point) (j : Journal α) :=
  p.possible.testBit 0 = true ∧ Loaded p.definite j ∧ Possible p.possible j

def Available (m : Method) (model : Model α) (a : Call α) (j : Journal α) (l : Nat) :=
  ((m.sites l).once = true → j l = none) ∧
    ∀ es ∈ (m.sites l).operands, ∀ e ∈ es, Needed model a j e

def Timeline (m : Method) (model : Model α) (a : Call α) :
    Journal α → List (Line α S) → Prop
  | _, [] => True
  | j, e :: es =>
    Available m model a j e.letter ∧
      Timeline m model a (record m j ⟨e.letter,0,0⟩ e.data.call) es

variable {p q : Point} {l : Nat}

theorem obtained (fit : mode.holds a) (h : Valid p j)
    (ok : sufficient m mode p l = true) : Available m model a j l := by
  obtain ⟨fresh,values⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,?_⟩
  · intro once
    have absent : p.possible.testBit l = false := by simpa [once] using fresh
    cases eq : j l with
    | none => rfl
    | some v => have no := h.2.2 l v eq; rw [absent] at no; contradiction
  · intro es hes e he
    exact read h.2.1 fit (List.all_eq_true.mp (List.all_eq_true.mp values es hes) e he)

theorem visit (fits : mode.holds a) (live : q.possible.testBit 0 = true)
    (pass : sufficient m mode p l = true)
    (must : subset q.definite (push m p.definite l) = true)
    (may : subset (push m p.possible l) q.possible = true)
    (valid : Valid p j) (b : Bool) (d : Span α S) {t : List (Line α S)}
    (tail : ∀ j', Valid q j' → Timeline m model a j' t) :
    Timeline m model a j (⟨l,b,d⟩ :: t) := by
  refine ⟨obtained fits valid pass,tail _ ⟨live,?_,?_⟩⟩
  · exact (valid.2.1.pushed m ⟨l,0,0⟩ d.call).restrict must
  · exact (valid.2.2.pushed m ⟨l,0,0⟩ d.call).enlarge may

theorem transfer (fits : mode.holds a) (live : q.possible.testBit 0 = true)
    {op : Action} (ok : transfers p q m mode op = true)
    (valid : Valid p j) (b : Bool) (d : Span α S) {t : List (Line α S)}
    (tail : ∀ j', Valid q j' → Timeline m model a j' t) :
    Timeline m model a j (emit b d op ++ t) := by
  cases op <;> simp only [transfers,Bool.and_eq_true] at ok
  case visit => exact visit fits live ok.1.1 ok.1.2 ok.2 valid true d tail
  case call => exact visit fits live ok.1.1 ok.1.2 ok.2 valid b d tail
  case predicate => exact visit fits live ok.1.1 ok.1.2 ok.2 valid b d tail
  all_goals exact tail _ ⟨live,valid.2.1.restrict ok.1,valid.2.2.enlarge ok.2⟩

variable {code : Graph} {facts : Facts}

theorem analysis (fits : mode.holds a)
    (cert : checkData m code mode facts = true)
    {pc : Nat} {s : Store} {t : List (Line α S)}
    (path : Path (narrow code m.tests mode.keep) pc s t) :
    (facts pc).need.holds s ∧
    ∀ j, Valid (facts pc) j → Timeline m model a j t := by
  simp only [checkData,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  induction path with
  | halt s =>
    rw [cert.1.2]
    exact ⟨trivial,fun _ _ => trivial⟩
  | @step e s t b d mem ok rest ih =>
    have check := cert.2 _ mem
    simp only [validate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at check
    have needed := backward ok ih.1
    have possible : back b (facts e.dst).need e.act ≠ .never :=
      fun h => by rw [h] at needed; contradiction
    have fitsBefore : (back b (facts e.dst).need e.act).weaker (facts e.src).need = true := by
      cases b
      · exact check.1.2
      · exact check.1.1
    refine ⟨Need.implies fitsBefore needed,?_⟩
    intro j valid
    rcases check.2 with (unreachable|off)|⟨live,step⟩
    · exact (possible (by cases b; exact unreachable.2; exact unreachable.1)).elim
    · rw [valid.1] at off; contradiction
    · exact transfer fits live step valid b d ih.2

theorem analyzed (fits : mode.holds a) (cert : checkData m code mode facts = true)
    {t : List (Line α S)} (path : Accepts (narrow code m.tests mode.keep) t) :
    Timeline m model a (fun _ => none) t := by
  obtain ⟨s,run⟩ := path
  apply (analysis fits cert run).2
  simp only [checkData,Bool.and_eq_true,beq_iff_eq] at cert
  refine ⟨cert.1.1.2,?_,?_⟩
  · simp [Loaded,cert.1.1.1]
  · simp [Possible]

theorem verified (stable : Stable m code) (a : Call α) :
    ∃ mode facts, mode.holds a ∧ checkData m code mode facts = true := by
  rcases stable.2 with ⟨facts,ok⟩|⟨t,choice⟩
  · exact ⟨.all,facts,trivial,ok⟩
  · obtain ⟨facts,ok⟩ := choice ((a.arg 6).tag == t)
    exact ⟨.split t ((a.arg 6).tag == t),facts,rfl,ok⟩

abbrev Log (α S : Type) := List (Tick (Span α S))

def updateLog (m : Method) (j : Journal α) : Tick (Span α S) → Journal α
  | .test _ => j
  | .call ref _ d => record m j ref d.call

def after (m : Method) (j : Journal α) (ts : Log α S) :=
  ts.foldl (updateLog m) j

def Timely (m : Method) (model : Model α) (a : Call α) : Journal α → Log α S → Prop
  | _, [] => True
  | j, .test g :: xs => Ready model a j g.expr ∧ Timely m model a j xs
  | j, .call ref _ d :: xs => Timely m model a (record m j ref d.call) xs

theorem timely_append {xs ys : Log α S} (hx : Timely m model a j xs)
    (hy : Timely m model a (after m j xs) ys) : Timely m model a j (xs ++ ys) := by
  induction xs generalizing j with
  | nil => exact hy
  | cons tk xs ih =>
    cases tk with
    | test g => exact ⟨hx.1,ih hx.2 hy⟩
    | call ref _ d => exact ih hx hy

theorem Loaded.kept (h : Loaded mask j) (m : Method) (r : SiteRef) (c : Call α) :
    Loaded mask (record m j r c) := by
  intro i hi
  rw [record]
  by_cases yes : ((m.sites r.letter).once && i == r.letter) = true
  · exact ⟨c.out,by rw [ite_eq_left yes]⟩
  · simpa only [ite_eq_right yes] using h i hi

theorem workers {o : Option SiteRef} {ts : Log α S} (run : Workers o ts)
    (loaded : Loaded mask j) :
    Timely m model a j ts ∧ Loaded mask (after m j ts) := by
  cases run with
  | none => exact ⟨trivial,loaded⟩
  | callbacks ref xs =>
    induction xs generalizing j with
    | nil => exact ⟨trivial,loaded⟩
    | cons x _ ih => exact ih (Loaded.kept loaded m ref x.call)

theorem earlier {r s : Register} {ts : Log α S} {op : Instruction}
    (run : Step op r ts s) (loaded : Loaded mask j) :
    Timely m model a j ts ∧ Loaded (written m mask op) (after m j ts) := by
  cases run with
  | put | unwrap => exact ⟨trivial,loaded⟩
  | visit r ref x => exact ⟨trivial,loaded.pushed m ref x.call⟩
  | @invoke o ts r ref d n how x sequence =>
    obtain ⟨ok,seen⟩ := workers (m := m) (model := model) (a := a) sequence loaded
    refine ⟨timely_append ok trivial,?_⟩
    rw [after,List.foldl_append]
    exact seen.pushed m ref x.call

theorem instructions {r s : Register} {ts : Log α S} {ops : List Instruction}
    (run : Steps ops r ts s) (loaded : Loaded mask j) :
    Timely m model a j ts ∧ Loaded (ops.foldl (written m) mask) (after m j ts) := by
  induction run generalizing j mask with
  | nil => exact ⟨trivial,loaded⟩
  | cons first _ ih =>
    obtain ⟨h,seen⟩ := earlier (m := m) (model := model) (a := a) first loaded
    obtain ⟨rest,seen'⟩ := ih seen
    exact ⟨timely_append h rest,by rw [after,List.foldl_append]; exact seen'⟩

theorem tested {gs : List Guard} (h : Loaded mask j)
    (readable : gs.all (fun g => available .all mask g.expr) = true)
    (x : Span α S) (ref : Option SiteRef) :
    Timely m model a j (gs.map Tick.test ++ markers x ref) ∧
      Loaded mask (after m j (gs.map Tick.test ++ markers x ref)) := by
  induction gs with
  | nil =>
    cases ref with
    | none => exact ⟨trivial,h⟩
    | some ref => exact ⟨trivial,Loaded.kept h m ref x.call⟩
  | cons g gs ih =>
    obtain ⟨ready,tail⟩ := Bool.and_eq_true_iff.mp readable
    have next := ih tail
    exact ⟨⟨exists_result (mode := .all) h trivial ready,next.1⟩,next.2⟩

theorem tests {entry : Nat → Nat} (checked : checkTests m entry = true)
    {pc : Nat} {r : Register} {ts : Log α S} (run : Walk m pc r ts)
    (loaded : Loaded (entry pc) j) : Timely m model a j ts := by
  induction run generalizing j with
  | done => exact trivial
  | @enter b r s dst xs ys zs member body term next ih =>
    have block := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 b member
    obtain ⟨valid,seen⟩ := instructions (m := m) (model := model) (a := a) body loaded
    rw [List.append_assoc]
    apply timely_append valid
    unfold HayateRustDataFlow.progress at block
    generalize shape : b.endOp.exits m.checked = ends at term
    cases term with
    | goto pc =>
      rw [shape] at block
      exact ih (seen.restrict block)
    | @branch arms arm x taken test =>
      rw [shape] at block
      obtain ⟨sub,readable⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp block arm taken)
      obtain ⟨ok,kept⟩ := tested (m := m) (model := model) (a := a) seen readable x arm.marker
      exact timely_append ok (ih (kept.restrict sub))

theorem switches (stable : Stable m code)
    {r : Register} {ts : Log α S} (run : Walk m 1 r ts) :
    Timely m model a (fun _ => none) ts := by
  obtain ⟨entry,ok⟩ := stable.1
  have start := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
  exact tests ok run (by simp [Loaded,start])

end
end FormalProof4FHE.HasteBoots.HayateRustAvailable
