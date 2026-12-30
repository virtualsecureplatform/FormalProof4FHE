module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! A successful continuation through either iterator outcome
lifts to the polynomial loop head. The singleton challenge goes into
both the value update and the new vector slot. -/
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
variable {j : Nat} {g : Slice X}
variable {poly draw : Nat → Cell X}

theorem prepare_polys
    (lt : i+1 < a.size) (fit : i+1 < 2^64)
    (tail : Ensures srv a 188 (w.each a i 0 .zero) h t) :
    Ensures srv a 175 (w.live a i) h t := by
  intro b
  let m := frame a b (w.live a i) h
  let v := site srv 175 m 1 177
  have test : follow srv.vm 175 m 2 = resume 181 277
      (if (i+1)%2^64 < a.size then some ((a.round ((i+1)%2^64)).cell,v) else none) := by rfl
  rw [Nat.mod_eq_of_lt fit,ite_eq_left lt] at test
  refine (redirect 2 test).mpr ?_
  refine (along (next := 188) 2 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem take_poly
    (lt : j < (a.polys i).len)
    (tail : Ensures srv a 194 ((282,.present ((a.polys i).get j))::w.each a i (j+1) g) h t) :
    Ensures srv a 188 (w.each a i j g) h t := by
  intro b
  let m := frame a b (w.each a i j g) h
  let v := before srv.vm 188 m
  have step : follow srv.vm 188 m 1 = resume 191 282 (moveNext v 281) := by rfl
  have here : v.slots 281 = .iter (a.polys i).len (a.polys i).get j := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_left lt] at step
  refine (redirect 1 step).mpr ?_
  refine (along (next := 194) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem end_polys
    (tail : Ensures srv a 193 (w.acc a i g) h t) :
    Ensures srv a 188 (w.each a i (a.polys i).len g) h t := by
  intro b
  let m := frame a b (w.each a i (a.polys i).len g) h
  let v := before srv.vm 188 m
  have step : follow srv.vm 188 m 1 = resume 191 282 (moveNext v 281) := by rfl
  have here : v.slots 281 = .iter (a.polys i).len (a.polys i).get (a.polys i).len := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_right (Nat.lt_irrefl _)] at step
  refine (redirect 1 step).mpr ?_
  refine (along (next := 193) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem poly_fields {x y : Cell X} {u : H}
    (op : srv.modify 21 w.tape [.word 10,.vector 2 poly] h = some (x,y,u))
    (tail : Ensures srv a 197 ((286,.vector 2 poly)::(w.move y).each a i j g) u t) :
    Ensures srv a 194 ((282,.present (.vector 2 poly))::w.each a i j g) h t := by
  intro b
  let m := frame a b ((282,.present (.vector 2 poly))::w.each a i j g) h
  let p := before srv.vm 194 m
  have jump : follow srv.vm 194 m 1 = resume 197 287
      (srv.update 21 69 [.word 10,.vector 2 poly] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem poly_draw {x y : Cell X} {u : H}
    (op : srv.modify 23 w.tape [.word 11,.word 1] h = some (x,y,u))
    (tail : Ensures srv a 200 ((295,x)::(286,.vector 2 poly)::(w.move y).each a i j g) u t) :
    Ensures srv a 197 ((286,.vector 2 poly)::w.each a i j g) h t := by
  intro b
  let m := frame a b ((286,.vector 2 poly)::w.each a i j g) h
  let p := before srv.vm 197 m
  have jump : follow srv.vm 197 m 1 = resume 200 295
      (srv.update 23 69 [.word 11,.word 1] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem poly_next {z : X} {x : Cell X} {u : H}
    (get : draw 0 = .custom z)
    (op : srv.read 52 [w.value,.vector 2 poly,.custom z] h = some (x,u))
    (tail : Ensures srv a 188 ({w with value := x}.each a i j (g.snoc (.custom z))) u t) :
    Ensures srv a 200 ((295,.vector 1 draw)::(286,.vector 2 poly)::w.each a i j g) h t := by
  intro b
  let m := frame a b ((295,.vector 1 draw)::(286,.vector 2 poly)::w.each a i j g) h
  let v := before srv.vm 200 m
  have step : follow srv.vm 200 m 1 = resume 204 293 (some (draw 0,v)) := by rfl
  rw [get] at step
  let n := v.write 293 (.custom z)
  refine (redirect 1 step).mpr ?_
  let p := site srv 204 n 1 209
  have jump : follow srv.vm 204 n 2 = resume 214 297
      (srv.plain 52 [w.value,.vector 2 poly,.custom z] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  refine (along (next := 188) 2 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
