module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFold

@[expose] public section
/-! On the last stage the verifier finishes the residual and tests
the final table against the claimed scalar. Only a false inequality
test can reach the zipped point checks. -/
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
variable {i : Nat} {s : Carry X}
variable {q : Bundle X} {points : Cell X}

def Bundle.final (q : Bundle X) (a : Args X) (i : Nat) : Live X :=
  [(185,q.cell),(198,a.last.cell),(120,(a.stage i).cell)]

theorem residual_finish (ok : Active srv a 157
    ((185,q.cell)::s.bound a i .absent points) h t) :
    ∃ x u, srv.read 37 [s.residual] h = some (x,u) ∧
      Active srv a 163 ((206,x)::q.final a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((185,q.cell)::s.bound a i .absent points) h
  let p := site srv 157 m 1 160
  have jump : follow srv.vm 157 m 2 = resume 163 206 (srv.plain 37 [s.residual] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

theorem final_dot {z : X} (ok : Active srv a 163 ((206,.custom z)::q.final a i) h t) :
    ∃ x u, srv.read 25 [.custom z,a.last.cell] h = some (x,u) ∧
      Active srv a 173 ((201,x)::q.final a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((206,.custom z)::q.final a i) h
  let p := site srv 163 m 2 170
  have jump : follow srv.vm 163 m 3 = resume 173 201
      (srv.plain 25 [.custom z,a.last.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

def Bundle.count (q : Bundle X) := min q.points.len q.values.len
def Bundle.item (q : Bundle X) (j : Nat) := Cell.pair (q.points.get j) (q.values.get j)

def Bundle.each (q : Bundle X) (a : Args X) (i j : Nat) : Live X :=
  (219,.iter q.count q.item j)::q.final a i

theorem final_check {val : Cell X} (ok : Active srv a 173 ((201,val)::q.final a i) h t) :
    ∃ u, srv.read 40 [val,q.value] h = some (.flag false,u) ∧
      Active srv a 198 (q.each a i 0) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((201,val)::q.final a i) h
  let p := before srv.vm 173 m
  have jump : follow srv.vm 173 m 1 = resume 176 199
      (srv.plain 40 [val,q.value] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  let n := applyRead p 199 x u
  have branch : follow srv.vm 176 n 1 = testCell x n 178 179 := by
    cases x <;> rfl
  rcases test_cases more branch with ⟨_,fail⟩ | ⟨rfl,pass⟩
  · exact False.elim (no_weight fail)
  have start : accepts srv.vm 198 (after srv.vm 179 n 6) t := (along 6 rfl).mp pass
  exact ⟨u,eq,retain start ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
