module
public import FormalProof4FHE.HasteBoots.HayateJointMachine

@[expose] public section
/-! Guard composition on normal paths. A failed test must
exclude every successful return, including any alternative choice of
the eventual transcript digest. -/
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


namespace Code

def guard (c : Code X H) (s : Site X H) (P : Prop) (t : Site X H) :=
  (P → c.leads s t) ∧ (¬P → c.rejects s)

variable {c : Code X H} {s t u : Site X H} {v : Cell X} {h : H} {P Q : Prop}

theorem guard.trans (l : c.guard s P t) (r : c.guard t Q u) :
    c.guard s (P ∧ Q) u := by
  refine ⟨fun x => (l.1 x.1).trans (r.1 x.2),fun bad => ?_⟩
  by_cases p : P
  · exact (l.1 p).reject (r.2 fun q => bad ⟨p,q⟩)
  exact l.2 p

theorem leads.guard (l : c.leads s t) (r : c.guard t P u) : c.guard s P u :=
  ⟨fun p => l.trans (r.1 p),fun p => l.reject (r.2 p)⟩

theorem guard.lead (l : c.guard s P t) (r : c.leads t u) : c.guard s P u :=
  ⟨fun p => (l.1 p).trans r,l.2⟩

theorem guard.change (l : c.guard s P t) (r : P ↔ Q) : c.guard s Q t :=
  propext r ▸ l

theorem guard.agree (l : c.guard s P t)
    (r : P → c.agrees t (.present v) h Q) : c.agrees s (.present v) h (P ∧ Q) := by
  by_cases p : P
  · exact ((l.1 p).agree (r p)).change (by simp [p])
  exact (l.2 p v h).change (by simp [p])

def split (c : Code X H) (s : Site X H) (condition : Prop) (yes no : Site X H) :=
  (condition → c.leads s yes) ∧ (¬condition → c.leads s no)

theorem branch {condition : Bool} {yes no : Site X H}
    (n : Nat)
    (step : ∀ b, c.run s b n =
      .atBlock (if condition then yes.pc else no.pc) (c.atSite s b n))
    (pos : ∀ b, yes.holds (c.atSite s b n))
    (neg : ∀ b, no.holds (c.atSite s b n)) :
    c.split s (condition = true) yes no := by
  constructor
  · intro hp
    exact path n (fun b => (step b).trans (by rw [ite_eq_left hp])) pos
  intro hp
  exact path n (fun b => (step b).trans (by rw [ite_eq_right hp])) neg

theorem comparison {bad x y : Nat}
    (n : Nat)
    (step : ∀ b, c.run s b n =
      .atBlock (if decide (x ≠ y) then bad else t.pc) (c.atSite s b n))
    (ok : ∀ b, t.holds (c.atSite s b n))
    (fail : ∀ m : Locals X H, ∀ a d,
      ¬c.vm.reaches c.body (.atBlock bad m) (.present a) d) : c.guard s (x = y) t := by
  constructor
  · intro same
    exact path n (fun b => (step b).trans (by simp [same])) ok
  intro diff a d b
  have eq := step b
  simp only [decide_eq_true_eq,ite_eq_left diff] at eq
  unfold attempts
  unfold run at eq
  rw [Machine.advance _ n,eq]
  exact iff_false_intro (fail _ _ _)

theorem returns_none {pc : Nat} {m : Locals X H} (n : Nat)
    (eq : c.vm.run c.body (.atBlock pc m) n = .returned .absent m.state) :
    ¬c.vm.reaches c.body (.atBlock pc m) (.present v) h := by
  rw [Machine.advance _ n,eq,Machine.returned_iff]
  simp [Cell.absent,Cell.present]

end Code
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
