module
public import FormalProof4FHE.HasteBoots.HayateRustBranches

@[expose] public section
/-!
# Reading arguments from the current register file
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRegisterReads

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustBranches
open HayateRustLocalSteps (Perform)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
/-- Immediate call operands use the current register contents and the
    outputs already recorded by this invocation. No solved equation or
    branch partition is an argument of the operational relation. -/
inductive Observe (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (f : Locals) :
    Journal α → S → Log α S → S → Journal α → Prop
  | done (j x : _) : Observe p m model a invoke f j x [] x j
  | test {j x ts y l g : _}
      (taken : Taken p model a (fetch j) f g)
      (tail : Observe p m model a invoke f j x ts y l) :
      Observe p m model a invoke f j x (.test g :: ts) y l
  | passed {j x t ts y l ref c : _}
      (values : Reads p model a (fetch j) f ref c)
      (matched : (m.sites ref.letter).equal = true → c.arg 0 = c.arg 1)
      (child : invoke (m.sites ref.letter).target c x t)
      (tail : Observe p m model a invoke f (record m j ref c) t ts y l) :
      Observe p m model a invoke f j x (.call ref true ⟨c,x,t⟩ :: ts) y l
  | failed {j x t ts y l : _} (ref : SiteRef) (c : Call α)
      (tail : Observe p m model a invoke f j t ts y l) :
      Observe p m model a invoke f j x (.call ref false ⟨c,x,t⟩ :: ts) y l

variable {D : Type} {xs ys : List (Tick D)}

def okTick (p : HayateRustAssignments.Program) (q : Equations)
    (k : Partition) (pc : Nat) (b : Bool) : Tick D → Bool
  | .test g => applies p q k.table k.split b g
  | .call ref _ _ => site p q k pc b ref

def Checked (p : HayateRustAssignments.Program) (q : Equations)
    (k : Partition) (pc : Nat) (ts : List (Tick D)) : Prop :=
  ∀ v ∈ ts, ∀ b, k.allow pc b = true → okTick p q k pc b v = true

theorem Checked.join (h : Checked p q k pc xs) (h' : Checked p q k pc ys) :
    Checked p q k pc (xs ++ ys) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (h v) (h' v)

theorem Checked.tail {u : Tick D} (h : Checked p q k pc (u :: xs)) : Checked p q k pc xs :=
  fun v hv => h v (List.mem_cons_of_mem _ hv)

structure Preserved (k : Partition) (pc : Nat) (model : Model α) (a : Call α)
    (j l : Journal α) (ts : Log α S) : Prop where
  prior : ∀ b, Current k pc model a l b → Current k pc model a j b
  guards : ∀ g, .test g ∈ ts → ∀ b, Current k pc model a l b → may k pc b g = true

theorem Preserved.aligned (after : Preserved k pc model a j l ts)
    (before : Aligned k pc model a f j) : Aligned k pc model a f l :=
  fun b h => before b (after.prior b h)
variable {strong : Invoke α S}

theorem Observe.performed
    (sub : ∀ {target a x y}, invoke target a x y → strong target a x y)
    (h : Observe p m model a invoke f j x ts y l)
    (cert : Checked p q k pc ts) (before : Aligned k pc model a f j) :
    Perform q m model a strong j x ts y l ∧ Preserved k pc model a j l ts := by
  induction h with
  | done => exact ⟨.done _ _,fun _ h => h,by simp⟩
  | @test _ _ _ _ _ g taken _ ih =>
    obtain ⟨ok,kept⟩ := before.test (q := q) (cert _ List.mem_cons_self) taken
    obtain ⟨steps,late⟩ := ih cert.tail before
    refine ⟨.test ok steps,late.prior,?_⟩
    intro u hu b hb
    rcases List.mem_cons.mp hu with eq|mem
    · cases eq
      exact kept b (late.prior _ hb)
    · exact late.guards u mem b hb
  | passed values matched child _ ih =>
    obtain ⟨args,early⟩ := before.read (q := q) (cert _ List.mem_cons_self) values
    obtain ⟨steps,late⟩ := ih cert.tail (before.restore early)
    refine ⟨.passed args matched (sub child) steps,fun b hb => (late.prior _ hb).after early,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq|mem
    · cases eq
    · exact late.guards u mem
  | failed ref c _ ih =>
    obtain ⟨steps,late⟩ := ih cert.tail before
    refine ⟨.failed ref c steps,late.prior,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq|mem
    · cases eq
    · exact late.guards u mem
theorem workers {w : Option SiteRef}
    (ok : ∀ b, k.allow pc b = true → HayateRustProvenance.optional p q k pc b w = true)
    (run : Workers w xs) : Checked p q k pc xs := by
  intro v mem
  cases run with
  | none => cases mem
  | callbacks _ _ =>
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    exact ok

theorem instruction {op : Instruction} {u v : Register}
    (ok : ∀ b, k.allow pc b = true → call p q k pc b op = true)
    (step : Step op u xs v) : Checked p q k pc xs := by
  cases step with
  | put | unwrap => intro _ h;cases h
  | visit =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ok
  | invoke _ _ _ _ _ _ callbacks =>
    apply Checked.join (workers (fun b hb => (Bool.and_eq_true_iff.mp (ok b hb)).2) callbacks)
    intro e he b hb
    obtain rfl := List.mem_singleton.mp he
    exact (Bool.and_eq_true_iff.mp (ok b hb)).1

theorem markers_ok {r : Option SiteRef} (x : D)
    (ok : ∀ b, k.allow pc b = true → HayateRustProvenance.optional p q k pc b r = true) :
    Checked p q k pc (markers x r) := by
  intro v hv
  cases r with
  | none => cases hv
  | some ref =>
    obtain rfl := List.mem_singleton.mp hv
    exact ok

theorem arm_ok {bb : Block} {u : Arm} (x : D)
    (ok : ∀ b, k.allow (bb.number+1) b = true → arm p q m k bb b u = true) :
    Checked p q k (bb.number+1) ((checks m bb u.dst).map Tick.test ++ markers x u.marker) := by
  apply Checked.join _ (markers_ok _ fun b hb =>
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok b hb)).1).1)
  intro v hv b hb
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
  exact List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok b hb)).1).2 g hg

theorem concatenate {z : S} {ys : Log α S} {r : Journal α}
    (first : Perform q m model a invoke j x ts y l)
    (last : Perform q m model a invoke l y ys z r) :
    Perform q m model a invoke j x (ts ++ ys) z r := by
  induction first with
  | done => exact last
  | test holds _ ih => exact .test holds (ih last)
  | passed read eq step _ ih => exact .passed read eq step (ih last)
  | failed r c _ ih => exact .failed r c (ih last)
end
end FormalProof4FHE.HasteBoots.HayateRustRegisterReads
