module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! The terminal comparisons reach the next point or the last
predicate when all the required equalities hold. -/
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
variable {i : Nat} {q : Bundle X}
variable {j : Nat}
variable {s : Carry X} {points : Cell X}

theorem residual_finish {x : Cell X} {u : H}
    (op : srv.read 37 [s.residual] h = some (x,u))
    (tail : Ensures srv a 163 ((206,x)::q.final a i) u t) :
    Ensures srv a 157 ((185,q.cell)::s.bound a i .absent points) h t := by
  intro b
  let m := frame a b (protect 157 ((185,q.cell)::s.bound a i .absent points)) h
  let p := site srv 157 m 1 160
  have jump : follow srv.vm 157 m 2 = resume 163 206 (srv.plain 37 [s.residual] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem final_dot {z : X} {x : Cell X} {u : H}
    (op : srv.read 25 [.custom z,a.last.cell] h = some (x,u))
    (tail : Ensures srv a 173 ((201,x)::q.final a i) u t) :
    Ensures srv a 163 ((206,.custom z)::q.final a i) h t := by
  intro b
  let m := frame a b (protect 163 ((206,.custom z)::q.final a i)) h
  let p := site srv 163 m 2 170
  have jump : follow srv.vm 163 m 3 = resume 173 201
      (srv.plain 25 [.custom z,a.last.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem final_check {val : Cell X} {u : H}
    (op : srv.read 40 [val,q.value] h = some (.flag false,u))
    (tail : Ensures srv a 198 (q.each a i 0) u t) :
    Ensures srv a 173 ((201,val)::q.final a i) h t := by
  intro b
  let m := frame a b (protect 173 ((201,val)::q.final a i)) h
  let p := before srv.vm 173 m
  have jump : follow srv.vm 173 m 1 = resume 176 199
      (srv.plain 40 [val,q.value] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  refine (along (next := 198) 7 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem take_point
    (lt : j < q.count)
    (tail : Ensures srv a 206 ((220,.present (q.item j))::q.each a i (j+1)) h t) :
    Ensures srv a 198 (q.each a i j) h t := by
  intro b
  let m := frame a b (protect 198 (q.each a i j)) h
  let v := before srv.vm 198 m
  have step : follow srv.vm 198 m 1 = resume 201 220 (moveNext v 219) := by rfl
  have here : v.slots 219 = .iter q.count q.item j := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_left lt] at step
  refine (redirect 1 step).mpr ?_
  refine (along (next := 206) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem end_points
    (tail : Ensures srv a 205 (q.final a i) h t) :
    Ensures srv a 198 (q.each a i q.count) h t := by
  intro b
  let m := frame a b (protect 198 (q.each a i q.count)) h
  let v := before srv.vm 198 m
  have step : follow srv.vm 198 m 1 = resume 201 220 (moveNext v 219) := by rfl
  have here : v.slots 219 = .iter q.count q.item q.count := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_right (Nat.lt_irrefl _)] at step
  refine (redirect 1 step).mpr ?_
  refine (along (next := 205) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem point_eq {v : X} {pt : Slice X} {x : Cell X} {u : H}
    (pnt : q.points.get j = pt.cell) (val : q.values.get j = .custom v)
    (op : srv.read 24 [pt.cell] h = some (x,u))
    (tail : Ensures srv a 215 ((233,x)::(225,.custom v)::q.each a i (j+1)) u t) :
    Ensures srv a 206 ((220,.present (q.item j))::q.each a i (j+1)) h t := by
  intro b
  unfold Bundle.item
  rw [val,pnt]
  let m := frame a b (protect 206 ((220,.present (.pair pt.cell (.custom v)))::q.each a i (j+1))) h
  let p := site srv 206 m 1 211
  have jump : follow srv.vm 206 m 2 = resume 215 233 (srv.plain 24 [pt.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem point_dot {v z : X} {x : Cell X} {u : H}
    (op : srv.read 25 [.custom z,a.last.cell] h = some (x,u))
    (tail : Ensures srv a 224 ((228,x)::(225,.custom v)::q.each a i j) u t) :
    Ensures srv a 215 ((233,.custom z)::(225,.custom v)::q.each a i j) h t := by
  intro b
  let m := frame a b (protect 215 ((233,.custom z)::(225,.custom v)::q.each a i j)) h
  let p := site srv 215 m 2 222
  have jump : follow srv.vm 215 m 3 = resume 224 228
      (srv.plain 25 [.custom z,a.last.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem point_check {v : X} {val : Cell X} {u : H}
    (op : srv.read 40 [val,.custom v] h = some (.flag false,u))
    (tail : Ensures srv a 198 (q.each a i j) u t) :
    Ensures srv a 224 ((228,val)::(225,.custom v)::q.each a i j) h t := by
  intro b
  let m := frame a b (protect 224 ((228,val)::(225,.custom v)::q.each a i j)) h
  let p := before srv.vm 224 m
  have jump : follow srv.vm 224 m 1 = resume 226 226 (srv.plain 40 [val,.custom v] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  refine (along (next := 198) 3 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
