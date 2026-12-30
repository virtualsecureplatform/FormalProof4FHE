module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameSite

@[expose] public section
/-! Track the first statement, the point request and the answer
frame through the release call instructions. -/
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
variable {root : X} {tape z : Cell X}

theorem root_slot (ok : Active srv a 50 [] h t) (eq : a.root = .custom root) :
    Active srv a 50 [(2,.custom root)] h t := by
  obtain ⟨b,run⟩ := ok
  exact retain run (kept a ⟨b,h⟩) rfl ⟨eq,trivial⟩

theorem start_call (same : a.root = .custom root) (ok : Active srv a 50 [(2,.custom root)] h t) :
    ∃ x u, srv.read 16 [setup a,.custom root,prepared a,a.targets.cell] h = some (x,u) ∧
      Active srv a 54 [(69,x)] u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(2,.custom root)] h
  let v := before srv.vm 50 m
  have jump : follow srv.vm 50 m 1 = resume 54 69
      (srv.plain 16 [setup a,.custom root,prepared a,a.targets.cell] v) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  refine ⟨x,u,eq,retain more ?_ rfl ⟨rfl,trivial⟩⟩
  exact ⟨rfl,same.symm,rfl,rfl,rfl,rfl,rfl⟩

theorem first_points (ok : Active srv a 54 [(69,tape)] h t) :
    ∃ y next u, srv.modify 17 tape [(a.stage 0).cell] h = some (y,next,u) ∧
      Active srv a 58 [(69,next),(74,y)] u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(69,tape)] h
  let v := before srv.vm 54 m
  have jump : follow srv.vm 54 m 1 = resume 58 74
      (srv.update 17 69 [(a.stage 0).cell] v) := by rfl
  obtain ⟨y,next,u,eq,more⟩ := write_out run jump
  exact ⟨y,next,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,trivial⟩⟩

theorem first_answers (ok : Active srv a 58 [(69,tape),(74,z)] h t) (pos : 0 < a.size) :
    ∃ y next u, srv.modify 21 tape [.word 6,(a.round 0).answers.cell] h = some (y,next,u) ∧
      Active srv a 72 [(69,next),(74,z)] u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(69,tape),(74,z)] h
  let v := before srv.vm 58 m
  have test : follow srv.vm 58 m 1 = resume 62 83
      (if 0 < a.size then some ((a.round 0).cell,v) else none) := by rfl
  rw [ite_eq_left pos] at test
  let w := v.write 83 (a.round 0).cell
  have enter : accepts srv.vm 62 w t := (redirect 1 test).mp run
  let p := site srv 62 w 1 68
  have jump : follow srv.vm 62 w 2 = resume 72 77
      (srv.update 21 69 [.word 6,(a.round 0).answers.cell] p) := by rfl
  obtain ⟨y,next,u,eq,more⟩ := write_out enter jump
  exact ⟨y,next,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,trivial⟩⟩

theorem first_draw (ok : Active srv a 72 [(69,tape),(74,z)] h t) (nz : (a.stage 0).rows ≠ 0) :
    ∃ y next u, srv.modify 23 tape [.word 7,.word (a.stage 0).rows.log2] h = some (y,next,u) ∧
      Active srv a 79 [(69,next),(74,z),(90,y)] u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(69,tape),(74,z)] h
  let v := before srv.vm 72 m
  have test : follow srv.vm 72 m 1 = resume 76 93
      (if (a.stage 0).rows = 0 then none else some (.word (a.stage 0).rows.log2,v)) := by rfl
  rw [ite_eq_right nz] at test
  let w := v.write 93 (.word (a.stage 0).rows.log2)
  have enter : accepts srv.vm 76 w t := (redirect 1 test).mp run
  let p := before srv.vm 76 w
  have jump : follow srv.vm 76 w 1 = resume 79 90
      (srv.update 23 69 [.word 7,.word (a.stage 0).rows.log2] p) := by rfl
  obtain ⟨y,next,u,eq,more⟩ := write_out enter jump
  exact ⟨y,next,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
