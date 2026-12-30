module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameService

@[expose] public section
/-! Project a normal accepting run to a list of live slots. The
existentially retained bank keeps every other slot arbitrary. Restoration
is justified by the original input references and explicit slot equations. -/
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



abbrev Live (X : Type) := List (Nat × Cell X)

def writeAll (bank : Bank X) : Live X → Bank X
  | [] => bank
  | (k,x)::xs => Bank.put (writeAll bank xs) k x

def frame (a : Args X) (b : Bank X) (xs : Live X) (h : H) : Locals X H :=
  ⟨writeAll (restore a ⟨b,h⟩).slots xs,h⟩

def Active (srv : Service X H) (a : Args X) (pc : Nat) (xs : Live X) (h t : H) :=
  ∃ b, accepts srv.vm pc (frame a b xs h) t

def Holds (m : Locals X H) : Live X → Prop
  | [] => True
  | (i,x)::xs => m.slots i = x ∧ Holds m xs

theorem unchanged {m : Locals X H} {xs : Live X} (ok : Holds m xs) :
    writeAll m.slots xs = m.slots := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,x⟩ := p
    rw [writeAll,ih ok.2,← ok.1]
    funext k
    rw [Bank.put]
    split
    · subst k
      rfl
    rfl

theorem retain {pc : Nat} {m : Locals X H} {xs : Live X}
    (run : accepts srv.vm pc m t) (fixed : Fixed a m) (eq : m.state = h)
    (ok : Holds m xs) : Active srv a pc xs h t := by
  subst h
  refine ⟨m.slots,?_⟩
  have fr : frame a m.slots xs m.state = m := by
    change Locals.mk (writeAll (restore a m).slots xs) m.state = m
    rw [fixed.id,unchanged ok]
  rw [fr]
  exact run

theorem started
    (ok : accepts srv.vm 0 (a.init h) t) (nz : a.nonzero) :
    a.checked ∧ Active srv a 50 [] h t := by
  obtain ⟨dims,run⟩ := (checked_iff srv.vm a h t nz).mp ok
  obtain ⟨same,keep⟩ := ready srv.vm a h
  exact ⟨dims,retain run keep same trivial⟩

def Owned (x : Cell X) := ∀ b, x.deref b = x

theorem owned_custom (x : X) : Owned (.custom x) := fun _ => rfl
theorem owned_slice (v : Slice X) : Owned v.cell := fun _ => rfl

def setup (a : Args X) : Cell X :=
  .pair (.vector (a.links+1) (fun i => (a.stage i).cell)) a.tag

def prepared (a : Args X) : Cell X := .pair a.weights.cell a.digest

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
