module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLive

@[expose] public section
/-! Re-enter an extracted helper using only the slots read on the
next path. Dead locals and earlier copies may have arbitrary values. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}

namespace Code


def ready (pc : Nat) (xs : Live X) (h : H) : Progress X H → Prop
  | .atBlock i m => i = pc ∧ m.state = h ∧ Holds m xs
  | _ => False

def Ensures (vm : Machine X H) (p : Body) (pc n : Nat) (xs : Live X) (h : H)
    (r : Option (Cell X × Cell X × H)) :=
  ∀ b : Bank X, observe vm p (vm.run p (.atBlock pc ⟨writeAll b xs,h⟩) n) = r

variable {vm : Machine X H} {p : Body} {pc n : Nat} {xs : Live X} {h : H}
    {r : Option (Cell X × Cell X × H)}

theorem Ensures.use (ok : Ensures vm p pc n xs h r) {o : Progress X H}
    (eq : ready pc xs h o) : observe vm p (vm.run p o n) = r := by
  cases o with
  | atBlock i m =>
    obtain ⟨rfl,rfl,hx⟩ := eq
    have result := ok m.slots
    rw [unchanged hx] at result
    exact result
  | _ => cases eq

theorem Ensures.advance (ok : Ensures vm p pc n xs h r) (k : Nat) {o : Progress X H}
    (eq : ready pc xs h (vm.run p o k)) : observe vm p (vm.run p o (k+n)) = r := by
  rw [Machine.run_add]
  exact ok.use eq

end Code

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
