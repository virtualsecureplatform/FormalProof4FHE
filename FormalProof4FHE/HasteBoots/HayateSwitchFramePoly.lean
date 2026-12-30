module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameBatch

@[expose] public section
/-! The polynomial iterator is loaded from the child round. Its actual
next operation determines whether another polynomial is absorbed or
the fold proceeds with the accumulated challenges. -/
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

def Slice.zero : Slice X := ⟨0,fun _ => .empty⟩

def Slice.snoc (g : Slice X) (v : Cell X) : Slice X :=
  ⟨g.len+1,fun k => if k = g.len then v else g.get k⟩

def Args.polys (a : Args X) (i : Nat) := (a.round (i+1)).polys

def Pending.acc (w : Pending X) (a : Args X) (i : Nat) (g : Slice X) : Live X :=
  (274,g.cell)::w.live a i

def Pending.each (w : Pending X) (a : Args X) (i j : Nat) (g : Slice X) : Live X :=
  (281,.iter (a.polys i).len (a.polys i).get j)::w.acc a i g

theorem prepare_polys (ok : Active srv a 175 (w.live a i) h t)
    (lt : i+1 < a.size) (fit : i+1 < 2^64) :
    Active srv a 188 (w.each a i 0 .zero) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (w.live a i) h
  let v := site srv 175 m 1 177
  have test : follow srv.vm 175 m 2 = resume 181 277
      (if (i+1)%2^64 < a.size then some ((a.round ((i+1)%2^64)).cell,v) else none) := by rfl
  rw [Nat.mod_eq_of_lt fit,ite_eq_left lt] at test
  let n := v.write 277 (a.round (i+1)).cell
  have enter : accepts srv.vm 181 n t := (redirect 2 test).mp run
  have more : accepts srv.vm 188 (after srv.vm 181 n 2) t := (along 2 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem take_poly (ok : Active srv a 188 (w.each a i j g) h t)
    (lt : j < (a.polys i).len) :
    Active srv a 194 ((282,.present ((a.polys i).get j))::w.each a i (j+1) g) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (w.each a i j g) h
  let v := before srv.vm 188 m
  have step : follow srv.vm 188 m 1 = resume 191 282 (moveNext v 281) := by rfl
  have here : v.slots 281 = .iter (a.polys i).len (a.polys i).get j := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_left lt] at step
  let n := (v.write 281 (.iter (a.polys i).len (a.polys i).get (j+1))).write 282
    (.present ((a.polys i).get j))
  have enter : accepts srv.vm 191 n t := (redirect 1 step).mp run
  have more : accepts srv.vm 194 (after srv.vm 191 n 1) t := (along 1 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem end_polys (ok : Active srv a 188 (w.each a i (a.polys i).len g) h t) :
    Active srv a 193 (w.acc a i g) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (w.each a i (a.polys i).len g) h
  let v := before srv.vm 188 m
  have step : follow srv.vm 188 m 1 = resume 191 282 (moveNext v 281) := by rfl
  have here : v.slots 281 = .iter (a.polys i).len (a.polys i).get (a.polys i).len := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_right (Nat.lt_irrefl _)] at step
  let n := v.write 282 .absent
  have enter : accepts srv.vm 191 n t := (redirect 1 step).mp run
  have more : accepts srv.vm 193 (after srv.vm 191 n 1) t := (along 1 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
