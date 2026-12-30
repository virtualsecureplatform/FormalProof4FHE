module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameIterator

@[expose] public section
/-! Evaluate the actual option discriminant returned by next. In
the populated arm, the index and both records advance together. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (m : Locals X H) (t : H)

theorem redirect {vm : Machine X H} {pc next : Nat} {m v : Locals X H} {t : H} (n : Nat)
    (eq : follow vm pc m n = .atBlock next v) : accepts vm pc m t ↔ accepts vm next v t := by
  unfold accepts
  rw [Machine.advance _ n]
  exact iff_of_eq (congrArg (fun o => (machine vm).reaches verify o (.flag true) t) eq)

def yesNext (i : Nat) :=
  ((inspectNext vm a m i).write 47 (.iter a.limit a.item (i+1))).write 48 (.present (a.item i))

def noNext (i : Nat) := (inspectNext vm a m i).write 48 .absent
def fetched (i : Nat) := after vm 49 (yesNext vm a m i) 1
def checkedAll (i : Nat) := after vm 49 (noNext vm a m i) 1

theorem next_more {i : Nat} (lt : i < a.limit) :
    accepts vm 47 (cursor a m i) t ↔ accepts vm 51 (fetched vm a m i) t := by
  have step : follow vm 47 (cursor a m i) 1 = .atBlock 49 (yesNext vm a m i) := by
    rw [iterator,moveNext,iterator_slot]
    dsimp only
    rw [ite_eq_left lt]
    rfl
  exact (redirect 1 step).trans (along 1 rfl)

theorem next_done {i : Nat} (le : a.limit ≤ i) :
    accepts vm 47 (cursor a m i) t ↔ accepts vm 50 (checkedAll vm a m i) t := by
  have step : follow vm 47 (cursor a m i) 1 = .atBlock 49 (noNext vm a m i) := by
    rw [iterator,moveNext,iterator_slot]
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_le le)]
    rfl
  exact (redirect 1 step).trans (along 1 rfl)

theorem checkedAll_fixed (i : Nat) :
    (checkedAll vm a m i).state = m.state ∧ Fixed a (checkedAll vm a m i) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def m60 (i : Nat) := after vm 51 (fetched vm a m i) 2

def Args.answerSize (a : Args X) (i : Nat) :=
  ((a.stage i).rows * (a.stage i).samples) % 2^64

theorem answers (i : Nat) :
    accepts vm 51 (fetched vm a m i) t ↔
      (a.round i).answers.len = a.answerSize i ∧ accepts vm 60 (m60 vm a m i) t :=
  checked (no := 59) 2 rfl (rejects 3 rfl)

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
