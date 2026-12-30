module
public import FormalProof4FHE.HasteBoots.HayateSwitchFramePoly

@[expose] public section
/-! Each child polynomial binds two fields before a singleton draw.
The same element at offset zero is passed to next and appended to
the vector used for the fold. -/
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
variable {j : Nat} {g : Slice X}
variable {poly draw : Nat → Cell X}

theorem poly_fields (ok : Active srv a 194
    ((282,.present (.vector 2 poly))::w.each a i j g) h t) :
    ∃ x y u, srv.modify 21 w.tape [.word 10,.vector 2 poly] h = some (x,y,u) ∧
      Active srv a 197 ((286,.vector 2 poly)::(w.move y).each a i j g) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((282,.present (.vector 2 poly))::w.each a i j g) h
  let p := before srv.vm 194 m
  have jump : follow srv.vm 194 m 1 = resume 197 287
      (srv.update 21 69 [.word 10,.vector 2 poly] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem poly_draw (ok : Active srv a 197 ((286,.vector 2 poly)::w.each a i j g) h t) :
    ∃ x y u, srv.modify 23 w.tape [.word 11,.word 1] h = some (x,y,u) ∧
      Active srv a 200 ((295,x)::(286,.vector 2 poly)::(w.move y).each a i j g) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((286,.vector 2 poly)::w.each a i j g) h
  let p := before srv.vm 197 m
  have jump : follow srv.vm 197 m 1 = resume 200 295
      (srv.update 23 69 [.word 11,.word 1] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem poly_next {z : X} (ok : Active srv a 200
    ((295,.vector 1 draw)::(286,.vector 2 poly)::w.each a i j g) h t)
    (get : draw 0 = .custom z) :
    ∃ x u, srv.read 52 [w.value,.vector 2 poly,.custom z] h = some (x,u) ∧
      Active srv a 188 ({w with value := x}.each a i j (g.snoc (.custom z))) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((295,.vector 1 draw)::(286,.vector 2 poly)::w.each a i j g) h
  let v := before srv.vm 200 m
  have step : follow srv.vm 200 m 1 = resume 204 293 (some (draw 0,v)) := by rfl
  rw [get] at step
  let n := v.write 293 (.custom z)
  have enter : accepts srv.vm 204 n t := (redirect 1 step).mp run
  let p := site srv 204 n 1 209
  have jump : follow srv.vm 204 n 2 = resume 214 297
      (srv.plain 52 [w.value,.vector 2 poly,.custom z] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out enter jump
  let r := applyRead p 297 x u
  have loop : accepts srv.vm 188 (after srv.vm 214 r 2) t := (along 2 rfl).mp more
  exact ⟨x,u,eq,retain loop ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
