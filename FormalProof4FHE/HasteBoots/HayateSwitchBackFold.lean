module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! The child view is reached after the residual fold and row
update, using a fresh lookup of the bound root. -/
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
variable {i : Nat} {w : Pending X}
variable {g : Slice X}

theorem residual_fold {x y : Cell X} {u : H}
    (op : srv.modify 48 w.residual [.word (a.stage (i+1)).width,g.cell] h = some (x,y,u))
    (tail : Ensures srv a 199 ({w with residual := y}.acc a i g) u t) :
    Ensures srv a 193 (w.acc a i g) h t := by
  intro b
  let m := frame a b (w.acc a i g) h
  let p := site srv 193 m 1 196
  have jump : follow srv.vm 193 m 2 = resume 199 304
      (srv.update 48 101 [.word (a.stage (i+1)).width,g.cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_rows {x : Cell X} {u : H}
    (op : srv.read 24 [g.cell] h = some (x,u))
    (tail : Ensures srv a 207 ((311,x)::w.live a i) u t) :
    Ensures srv a 199 (w.acc a i g) h t := by
  intro b
  let m := frame a b (w.acc a i g) h
  let p := site srv 199 m 1 202
  have jump : follow srv.vm 199 m 2 = resume 207 311 (srv.plain 24 [g.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem advance_child {root rows : X}
    (lt : i < a.roots.len) (key : a.roots.get i = .custom root)
    (tail : Ensures srv a 99 ((w.advance root rows).live a (i+1)) h t) :
    Ensures srv a 207 ((311,.custom rows)::w.live a i) h t := by
  intro b
  let m := frame a b ((311,.custom rows)::w.live a i) h
  let v := site srv 207 m 1 212
  have jump : follow srv.vm 207 m 2 = resume 216 319
      (if i < a.roots.len then some (a.roots.get i,v) else none) := by rfl
  rw [ite_eq_left lt,key] at jump
  refine (redirect 2 jump).mpr ?_
  refine (along (next := 99) 4 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
