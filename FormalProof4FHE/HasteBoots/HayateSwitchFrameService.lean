module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameChecked

@[expose] public section
/-! Local effects at the monomorphized call sites. Read-only
calls receive values. A mutable primitive also receives the current
receiver and may replace that receiver. It cannot change other locals. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}


structure Service (X H : Type) where
  global : Bank X
  read : Nat → List (Cell X) → H → Option (Cell X × H)
  modify : Nat → Cell X → List (Cell X) → H → Option (Cell X × Cell X × H)

namespace Service
variable (srv : Service X H)

def plain (id : Nat) (args : List (Cell X)) (m : Locals X H) : Reply X H :=
  (srv.read id args m.state).map fun (out,h) => (out,⟨m.slots,h⟩)

def update (id p : Nat) (args : List (Cell X)) (m : Locals X H) : Reply X H :=
  (srv.modify id (m.slots p) args m.state).map fun (out,v,h) =>
    (out,⟨m.slots.put p v,h⟩)

def invoke : Calls X H := fun id args m =>
  match id, args with
  | 17,.ptr p::xs | 21,.ptr p::xs | 23,.ptr p::xs | 30,.ptr p::xs
  | 32,.ptr p::xs | 39,.ptr p::xs | 48,.ptr p::xs | 51,.ptr p::xs => srv.update id p xs m
  | 38,[claims,.ptr p] => srv.update id p [claims] m
  | 16,_ | 24,_ | 25,_ | 26,_ | 29,_ | 34,_ | 35,_ | 36,_ | 37,_ | 40,_ | 52,_ =>
    srv.plain id args m
  | _,_ => none

def vm : Machine X H := ⟨srv.global,srv.invoke⟩

def applyRead (m : Locals X H) (dest : Nat) (v : Cell X) (h : H) : Locals X H :=
  ⟨m.slots.put dest v,h⟩

def applyWrite (m : Locals X H) (dest receiver : Nat) (v next : Cell X) (h : H) : Locals X H :=
  ⟨(m.slots.put receiver next).put dest v,h⟩

variable {pc len id dest next receiver : Nat} {args : List (Cell X)}
    {m v : Locals X H} {t h : H} {out value : Cell X}

theorem plain_step
    (jump : follow srv.vm pc m len = resume next dest (srv.plain id args v))
    (call : srv.read id args v.state = some (out,h)) :
    accepts srv.vm pc m t ↔ accepts srv.vm next (applyRead v dest out h) t := by
  rw [plain,call] at jump
  exact redirect len jump

theorem write_step
    (jump : follow srv.vm pc m len = resume next dest (srv.update id receiver args v))
    (call : srv.modify id (v.slots receiver) args v.state = some (out,value,h)) :
    accepts srv.vm pc m t ↔ accepts srv.vm next (applyWrite v dest receiver out value h) t := by
  rw [update,call] at jump
  exact redirect len jump

end Service

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
