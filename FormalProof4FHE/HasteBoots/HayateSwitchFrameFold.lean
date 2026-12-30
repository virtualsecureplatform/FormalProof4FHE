module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameChallenge

@[expose] public section
/-! After the last polynomial, both the residual and row weights
use the accumulated challenge vector. The root for the next stage
is read from the same slot as the bound digest. -/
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
variable {i : Nat} {w : Pending X}
variable {g : Slice X}

theorem residual_fold (ok : Active srv a 193 (w.acc a i g) h t) :
    ∃ x y u, srv.modify 48 w.residual [.word (a.stage (i+1)).width,g.cell] h = some (x,y,u) ∧
      Active srv a 199 ({w with residual := y}.acc a i g) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (w.acc a i g) h
  let p := site srv 193 m 1 196
  have jump : follow srv.vm 193 m 2 = resume 199 304
      (srv.update 48 101 [.word (a.stage (i+1)).width,g.cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem child_rows (ok : Active srv a 199 (w.acc a i g) h t) :
    ∃ x u, srv.read 24 [g.cell] h = some (x,u) ∧
      Active srv a 207 ((311,x)::w.live a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (w.acc a i g) h
  let p := site srv 199 m 1 202
  have jump : follow srv.vm 199 m 2 = resume 207 311 (srv.plain 24 [g.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def Pending.advance (w : Pending X) (root rows : X) : Carry X :=
  ⟨root,w.tape,w.points,rows,w.value,w.residual⟩

theorem advance_child {root rows : X}
    (ok : Active srv a 207 ((311,.custom rows)::w.live a i) h t)
    (lt : i < a.roots.len) (key : a.roots.get i = .custom root) :
    Active srv a 99 ((w.advance root rows).live a (i+1)) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((311,.custom rows)::w.live a i) h
  let v := site srv 207 m 1 212
  have jump : follow srv.vm 207 m 2 = resume 216 319
      (if i < a.roots.len then some (a.roots.get i,v) else none) := by rfl
  rw [ite_eq_left lt,key] at jump
  let n := v.write 319 (.custom root)
  have enter : accepts srv.vm 216 n t := (redirect 2 jump).mp run
  have more : accepts srv.vm 99 (after srv.vm 216 n 4) t := (along 4 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
