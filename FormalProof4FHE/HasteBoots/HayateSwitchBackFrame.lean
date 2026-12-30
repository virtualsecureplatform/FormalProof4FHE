module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameReturn

@[expose] public section
/-! For completeness use universal quantification over dead locals.
Only the flags read by the terminal drop ladder are needed in addition
to the forward live set. Two flags are cleared by moving claims and the
third by consuming the residual. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
open Service
variable {H : Type} {srv : Service X H} {a : Args X} {h t : H}

namespace Back


def protect (pc : Nat) (xs : Live X) : Live X :=
  match pc with
  | 157 => (324,.flag false)::(326,.flag false)::xs
  | 163 | 173 | 198 | 206 | 215 | 224 | 205 =>
    (324,.flag false)::(326,.flag false)::(325,.flag false)::xs
  | _ => xs

def Ensures (srv : Service X H) (a : Args X) (pc : Nat) (xs : Live X) (h t : H) :=
  ∀ b, accepts srv.vm pc (frame a b (protect pc xs) h) t

theorem resume_of {m : Locals X H} {xs : Live X} {pc : Nat}
    (tail : Ensures srv a pc xs h t) (fixed : Fixed a m) (eq : m.state = h)
    (ok : Holds m (protect pc xs)) : accepts srv.vm pc m t := by
  subst h
  have run := tail m.slots
  change accepts srv.vm pc
    ⟨writeAll (restore a m).slots (protect pc xs),m.state⟩ t at run
  rw [fixed.id,unchanged ok] at run
  exact run

theorem start (nz : a.nonzero) (ok : a.checked) (tail : Ensures srv a 50 [] h t) :
    accepts srv.vm 0 (a.init h) t := by
  obtain ⟨same,keep⟩ := ready srv.vm a h
  exact (checked_iff srv.vm a h t nz).mpr ⟨ok,resume_of tail keep same trivial⟩

theorem root_slot {root : X} (eq : a.root = .custom root)
    (tail : Ensures srv a 50 [(2,.custom root)] h t) : Ensures srv a 50 [] h t := by
  intro b
  exact resume_of tail (kept a ⟨b,h⟩) rfl ⟨eq,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
