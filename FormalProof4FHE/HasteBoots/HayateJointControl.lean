module
public import FormalProof4FHE.HasteBoots.HayateJointCodeBodies
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLive

@[expose] public section
/-! Composable normal executions of the extracted bodies. Each
boundary specifies live locals and the whole hash cursor. No constraint
is imposed on a dead local. Rejection may either return None or have
no normal successor. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


structure Site (X H : Type) where
  pc : Nat
  keep : Live X
  state : H

namespace Site

def load (s : Site X H) (bank : Bank X) : Locals X H :=
  ⟨writeAll bank s.keep,s.state⟩

def start (s : Site X H) (bank : Bank X) : Progress X H :=
  .atBlock s.pc (s.load bank)

def holds (s : Site X H) (m : Locals X H) := m.state = s.state ∧ Holds m s.keep

theorem reset {s : Site X H} {m : Locals X H} (ok : s.holds m) : s.load m.slots = m := by
  rw [load,← ok.1,unchanged ok.2]

end Site

structure Code (X H : Type) where
  body : Body
  vm : Machine X H

namespace Code

variable (c : Code X H)

def run (s : Site X H) (b : Bank X) (n : Nat) := c.vm.run c.body (s.start b) n

def atSite (s : Site X H) (b : Bank X) (n : Nat) :=
  match c.run s b n with
  | .atBlock _ m => m
  | _ => s.load b

def leads (s t : Site X H) : Prop :=
  ∀ b, ∃ n m, c.run s b n = .atBlock t.pc m ∧ t.holds m

def attempts (s : Site X H) (b : Bank X) (v : Cell X) (h : H) :=
  c.vm.reaches c.body (s.start b) v h

def agrees (s : Site X H) (v : Cell X) (h : H) (P : Prop) :=
  ∀ b, c.attempts s b v h ↔ P

def rejects (s : Site X H) :=
  ∀ v h, c.agrees s (.present v) h False

variable {c} {s t u : Site X H} {v : Cell X} {h : H} {P Q : Prop}

theorem path (n : Nat)
    (pc : ∀ b, c.run s b n = .atBlock t.pc (c.atSite s b n))
    (ok : ∀ b, t.holds (c.atSite s b n)) : c.leads s t :=
  fun b => ⟨n,_,pc b,ok b⟩

theorem leads.trans (l : c.leads s t) (r : c.leads t u) : c.leads s u := by
  intro b
  obtain ⟨i,m,eq,ok⟩ := l b
  obtain ⟨j,m',eq',ok'⟩ := r m.slots
  refine ⟨i+j,m',?_,ok'⟩
  unfold run at *
  rw [Machine.run_add,eq]
  rw [Site.start,Site.reset ok] at eq'
  exact eq'

theorem leads.agree (l : c.leads s t) (r : c.agrees t v h P) : c.agrees s v h P := by
  intro b
  obtain ⟨n,m,eq,ok⟩ := l b
  have aft := r m.slots
  unfold attempts at *
  rw [Site.start,Site.reset ok] at aft
  rw [Machine.advance _ n]
  unfold run at eq
  rw [eq]
  exact aft

theorem leads.reject (l : c.leads s t) (r : c.rejects t) : c.rejects s :=
  fun v h => l.agree (r v h)

theorem agrees.change (l : c.agrees s v h P) (r : P ↔ Q) : c.agrees s v h Q :=
  fun b => (l b).trans r

theorem stopped {bank : Bank X} {n : Nat} (eq : c.run s bank n = .stopped) :
    ¬c.attempts s bank v h := by
  unfold attempts
  unfold run at eq
  rw [Machine.advance _ n,eq]
  rintro ⟨k,hk⟩
  have nil : c.vm.run c.body .stopped k = .stopped := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Machine.run,ih]; rfl
  rw [nil] at hk
  contradiction

theorem unavailable (n : Nat) (eq : ∀ b, c.run s b n = .stopped) : c.rejects s :=
  fun _ _ b => iff_false_intro (stopped (eq b))

theorem ends (n : Nat) {ans : Cell X} {out : H}
    (eq : ∀ b, c.run s b n = .returned ans out) :
    c.agrees s v h (ans = v ∧ out = h) := by
  intro b
  have e := eq b
  unfold run at e
  unfold attempts
  rw [Machine.advance _ n,e,Machine.returned_iff]

theorem absent (n : Nat) {out : H}
    (eq : ∀ b, c.run s b n = .returned .absent out) : c.rejects s := by
  intro v h
  apply (ends n eq).change
  simp [Cell.absent,Cell.present]

end Code
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
