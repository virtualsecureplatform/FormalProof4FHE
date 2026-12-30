module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFetch

@[expose] public section
/-! The first round has no sumcheck polynomials. Later rounds
use the declared row count, the u32 logarithm and its usize cast. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (m : Locals X H) (t : H)

def Args.polySize (a : Args X) (i : Nat) :=
  if i = 0 then 0 else (a.stage i).rows.log2

def m70 (j : Nat) := after vm 60 (m60 vm a m (j+1)) 2

def m75 (j : Nat) := (before vm 70 (m70 vm a m j)).write 67 (.word (a.stage (j+1)).rows.log2)

def m73 : Nat → Locals X H
  | 0 => after vm 60 (m60 vm a m 0) 3
  | j+1 => after vm 75 (m75 vm a m j) 1

theorem log_row (j : Nat) (nz : (a.stage (j+1)).rows ≠ 0) :
    follow vm 70 (m70 vm a m j) 1 = .atBlock 75 (m75 vm a m j) := by
  have eq : follow vm 70 (m70 vm a m j) 1 = resume 75 67
      (if (a.stage (j+1)).rows = 0 then none
        else some (.word (a.stage (j+1)).rows.log2,before vm 70 (m70 vm a m j))) := by rfl
  rw [eq,ite_eq_right nz]
  rfl

theorem to_count (i : Nat) (nz : (a.stage i).rows ≠ 0) :
    accepts vm 60 (m60 vm a m i) t ↔ accepts vm 73 (m73 vm a m i) t := by
  cases i with
  | zero => exact along 3 rfl
  | succ j =>
    refine (redirect (next := 70) (v := m70 vm a m j) 2 rfl).trans ?_
    exact (redirect 1 (log_row vm a m j nz)).trans (along 1 rfl)

def m78 (i : Nat) := after vm 73 (m73 vm a m i) 1

theorem polys (i : Nat) :
    accepts vm 73 (m73 vm a m i) t ↔
      (a.round i).polys.len = a.polySize i ∧ accepts vm 78 (m78 vm a m i) t := by
  cases i <;> exact checked (no := 77) 1 rfl (rejects 3 rfl)

def nextFrame (i : Nat) := after vm 78 (m78 vm a m i) 1

theorem preserved (i : Nat) :
    let v := nextFrame vm a m i
    v.state = m.state ∧ Fixed a v ∧ v.slots 47 = .iter a.limit a.item (i+1) := by
  cases i <;> exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
