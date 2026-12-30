module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFinal

@[expose] public section
/-! The terminal iterator is the zip of points with values. On a
normal accepted path it checks every entry of their common prefix
in order. Its exact length, including a possible empty prefix, is
retained here. -/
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
variable {i : Nat} {q : Bundle X}
variable {j : Nat}

theorem take_point (ok : Active srv a 198 (q.each a i j) h t)
    (lt : j < q.count) :
    Active srv a 206 ((220,.present (q.item j))::q.each a i (j+1)) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (q.each a i j) h
  let v := before srv.vm 198 m
  have step : follow srv.vm 198 m 1 = resume 201 220 (moveNext v 219) := by rfl
  have here : v.slots 219 = .iter q.count q.item j := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_left lt] at step
  let n := (v.write 219 (.iter q.count q.item (j+1))).write 220 (.present (q.item j))
  have enter : accepts srv.vm 201 n t := (redirect 1 step).mp run
  have more : accepts srv.vm 206 (after srv.vm 201 n 1) t := (along 1 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem end_points (ok : Active srv a 198 (q.each a i q.count) h t) :
    Active srv a 205 (q.final a i) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (q.each a i q.count) h
  let v := before srv.vm 198 m
  have step : follow srv.vm 198 m 1 = resume 201 220 (moveNext v 219) := by rfl
  have here : v.slots 219 = .iter q.count q.item q.count := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_right (Nat.lt_irrefl _)] at step
  let n := v.write 220 .absent
  have enter : accepts srv.vm 201 n t := (redirect 1 step).mp run
  have more : accepts srv.vm 205 (after srv.vm 201 n 1) t := (along 1 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,trivial⟩

theorem point_eq {v : X} {pt : Slice X}
    (ok : Active srv a 206 ((220,.present (q.item j))::q.each a i (j+1)) h t)
    (pnt : q.points.get j = pt.cell) (val : q.values.get j = .custom v) :
    ∃ x u, srv.read 24 [pt.cell] h = some (x,u) ∧
      Active srv a 215 ((233,x)::(225,.custom v)::q.each a i (j+1)) u t := by
  obtain ⟨b,run⟩ := ok
  unfold Bundle.item at run
  rw [val,pnt] at run
  let m := frame a b ((220,.present (.pair pt.cell (.custom v)))::q.each a i (j+1)) h
  let p := site srv 206 m 1 211
  have jump : follow srv.vm 206 m 2 = resume 215 233 (srv.plain 24 [pt.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem point_dot {v z : X} (ok : Active srv a 215
    ((233,.custom z)::(225,.custom v)::q.each a i j) h t) :
    ∃ x u, srv.read 25 [.custom z,a.last.cell] h = some (x,u) ∧
      Active srv a 224 ((228,x)::(225,.custom v)::q.each a i j) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((233,.custom z)::(225,.custom v)::q.each a i j) h
  let p := site srv 215 m 2 222
  have jump : follow srv.vm 215 m 3 = resume 224 228
      (srv.plain 25 [.custom z,a.last.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem point_check {v : X} {val : Cell X}
    (ok : Active srv a 224 ((228,val)::(225,.custom v)::q.each a i j) h t) :
    ∃ u, srv.read 40 [val,.custom v] h = some (.flag false,u) ∧
      Active srv a 198 (q.each a i j) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((228,val)::(225,.custom v)::q.each a i j) h
  let p := before srv.vm 224 m
  have jump : follow srv.vm 224 m 1 = resume 226 226 (srv.plain 40 [val,.custom v] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  let n := applyRead p 226 x u
  have branch : follow srv.vm 226 n 1 = testCell x n 227 228 := by
    cases x <;> rfl
  rcases test_cases more branch with ⟨_,fail⟩ | ⟨rfl,pass⟩
  · exact False.elim (no_point fail)
  have again : accepts srv.vm 198 (after srv.vm 228 n 2) t := (along 2 rfl).mp pass
  exact ⟨u,eq,retain again ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
