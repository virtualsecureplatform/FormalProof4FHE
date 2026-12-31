module
public import FormalProof4FHE.HasteBoots.HayateJointControl

@[expose] public section
/-! A partial call returns the unique value of a normal
execution, regardless of its step count. This definition is useful
for nested calls with data-dependent loop lengths. -/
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

variable (c : Code X H) (s : Site X H)

def normal : Option (Cell X × H) :=
  if e : ∃ r : Cell X × H, c.attempts s (fun _ => .empty) r.1 r.2
  then some e.choose else none

variable {c s} {x y : Cell X} {h t : H} {b : Bank X}

theorem unique (l : c.attempts s b x h) (r : c.attempts s b y t) :
    x = y ∧ h = t := by
  obtain ⟨i,l⟩ := l
  obtain ⟨j,r⟩ := r
  have eq : c.vm.run c.body (s.start b) (i+j) = .returned x h := by
    rw [Machine.run_add,l,Machine.returned]
  rw [Nat.add_comm,Machine.run_add,r,Machine.returned] at eq
  exact Progress.returned.inj eq.symm

theorem normal_iff : c.normal s = some (x,h) ↔ c.attempts s (fun _ => .empty) x h := by
  unfold normal
  split
  · next e =>
      constructor
      · intro eq
        have out := e.choose_spec
        rw [Option.some.inj eq] at out
        exact out
      intro r
      exact congrArg some (Prod.ext (unique e.choose_spec r).1 (unique e.choose_spec r).2)
  · next e =>
      exact ⟨(by intro eq; cases eq),fun r => False.elim (e ⟨(x,h),r⟩)⟩

theorem reached (ok : c.agrees s x h True) : c.normal s = some (x,h) :=
  normal_iff.mpr ((ok _).mpr trivial)

end Code
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
