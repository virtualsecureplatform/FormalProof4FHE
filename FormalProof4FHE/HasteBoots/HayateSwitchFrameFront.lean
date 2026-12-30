module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameInput

@[expose] public section
/-! Evaluate the five initial length comparisons and their reject
branches directly on the release blocks. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (h : H)

def start := a.init h
def m12 := after vm 0 (start a h) 6

theorem target_check :
    follow vm 0 (start a h) 6 =
      .atBlock (if decide (a.targets.len ≠ (a.stage 0).rows) then 11 else 12) (m12 vm a h) := by
  rfl

theorem fail_11 (m : Locals X H) (t : H) : ¬accepts vm 11 m t :=
  rejects 3 rfl

theorem checked {vm : Machine X H} {pc yes no : Nat} {m m' : Locals X H}
    {x y : Nat} {t : H} (n : Nat)
    (eq : follow vm pc m n = .atBlock (if decide (x ≠ y) then no else yes) m')
    (bad : ¬accepts vm no m' t) :
    accepts vm pc m t ↔ x = y ∧ accepts vm yes m' t := by
  have link : accepts vm pc m t ↔
      accepts vm (if decide (x ≠ y) then no else yes) m' t := by
    unfold accepts
    rw [Machine.advance _ n]
    exact iff_of_eq (congrArg (fun o => (machine vm).reaches verify o (.flag true) t) eq)
  rw [link]
  by_cases e : x = y
  · simp [e]
  simp [e,bad]

structure Fixed (m : Locals X H) : Prop where
  setup : m.slots 1 = (a.init m.state).slots 1
  root : m.slots 2 = a.root
  weights : m.slots 3 = (a.init m.state).slots 3
  targets : m.slots 4 = a.targets.cell
  proof : m.slots 5 = (a.init m.state).slots 5
  head : m.slots 6 = (a.stage 0).cell
  last : m.slots 9 = (a.stage a.links).cell

def restore (m : Locals X H) : Locals X H :=
  ⟨fun k =>
    if k = 1 then (a.init m.state).slots 1
    else if k = 2 then a.root
    else if k = 3 then (a.init m.state).slots 3
    else if k = 4 then a.targets.cell
    else if k = 5 then (a.init m.state).slots 5
    else if k = 6 then (a.stage 0).cell
    else if k = 9 then (a.stage a.links).cell
    else m.slots k,m.state⟩

theorem Fixed.id {a : Args X} {m : Locals X H} (ok : Fixed a m) : restore a m = m := by
  have eq : (restore a m).slots = m.slots := by
    funext k
    simp only [restore]
    split
    · subst k
      exact ok.setup.symm
    split
    · subst k
      exact ok.root.symm
    split
    · subst k
      exact ok.weights.symm
    split
    · subst k
      exact ok.targets.symm
    split
    · subst k
      exact ok.proof.symm
    split
    · subst k
      exact ok.head.symm
    split
    · subst k
      exact ok.last.symm
    rfl
  exact congrArg (fun slots => Locals.mk slots m.state) eq

theorem saved : Fixed a (m12 vm a h) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
