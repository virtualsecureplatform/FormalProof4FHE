module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! The header calls take a checked frame to the first live loop state. -/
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
variable {root rows : X} {tape z value residual : Cell X} {γ : Slice X}

theorem start_call (same : a.root = .custom root) {x : Cell X} {u : H}
    (op : srv.read 16 [setup a,.custom root,prepared a,a.targets.cell] h = some (x,u))
    (tail : Ensures srv a 54 [(69,x)] u t) :
    Ensures srv a 50 [(2,.custom root)] h t := by
  intro b
  let m := frame a b [(2,.custom root)] h
  let v := before srv.vm 50 m
  have jump : follow srv.vm 50 m 1 = resume 54 69
      (srv.plain 16 [setup a,.custom root,prepared a,a.targets.cell] v) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,same.symm,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,trivial⟩

theorem first_points {y next : Cell X} {u : H}
    (op : srv.modify 17 tape [(a.stage 0).cell] h = some (y,next,u))
    (tail : Ensures srv a 58 [(69,next),(74,y)] u t) :
    Ensures srv a 54 [(69,tape)] h t := by
  intro b
  let m := frame a b [(69,tape)] h
  let v := before srv.vm 54 m
  have jump : follow srv.vm 54 m 1 = resume 58 74
      (srv.update 17 69 [(a.stage 0).cell] v) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,trivial⟩

theorem first_answers {y next : Cell X} {u : H}
    (pos : 0 < a.size)
    (op : srv.modify 21 tape [.word 6,(a.round 0).answers.cell] h = some (y,next,u))
    (tail : Ensures srv a 72 [(69,next),(74,z)] u t) :
    Ensures srv a 58 [(69,tape),(74,z)] h t := by
  intro b
  let m := frame a b [(69,tape),(74,z)] h
  let v := before srv.vm 58 m
  have test : follow srv.vm 58 m 1 = resume 62 83
      (if 0 < a.size then some ((a.round 0).cell,v) else none) := by rfl
  rw [ite_eq_left pos] at test
  let w := v.write 83 (a.round 0).cell
  refine (redirect 1 test).mpr ?_
  let p := site srv 62 w 1 68
  have jump : follow srv.vm 62 w 2 = resume 72 77
      (srv.update 21 69 [.word 6,(a.round 0).answers.cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,trivial⟩

theorem first_draw {y next : Cell X} {u : H}
    (nz : (a.stage 0).rows ≠ 0)
    (op : srv.modify 23 tape [.word 7,.word (a.stage 0).rows.log2] h = some (y,next,u))
    (tail : Ensures srv a 79 [(69,next),(74,z),(90,y)] u t) :
    Ensures srv a 72 [(69,tape),(74,z)] h t := by
  intro b
  let m := frame a b [(69,tape),(74,z)] h
  let v := before srv.vm 72 m
  have test : follow srv.vm 72 m 1 = resume 76 93
      (if (a.stage 0).rows = 0 then none else some (.word (a.stage 0).rows.log2,v)) := by rfl
  rw [ite_eq_right nz] at test
  let w := v.write 93 (.word (a.stage 0).rows.log2)
  refine (redirect 1 test).mpr ?_
  let p := before srv.vm 76 w
  have jump : follow srv.vm 76 w 1 = resume 79 90
      (srv.update 23 69 [.word 7,.word (a.stage 0).rows.log2] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,trivial⟩

theorem first_eq {x : Cell X} {u : H}
    (op : srv.read 24 [γ.cell] h = some (x,u))
    (tail : Ensures srv a 83 [(69,tape),(74,z),(85,x)] u t) :
    Ensures srv a 79 [(69,tape),(74,z),(90,γ.cell)] h t := by
  intro b
  let m := frame a b [(69,tape),(74,z),(90,γ.cell)] h
  let p := site srv 79 m 1 81
  have jump : follow srv.vm 79 m 2 = resume 83 85 (srv.plain 24 [γ.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,trivial⟩

theorem first_dot {x : Cell X} {u : H}
    (op : srv.read 25 [.custom rows,a.targets.cell] h = some (x,u))
    (tail : Ensures srv a 88 [(69,tape),(74,z),(85,.custom rows),(95,x)] u t) :
    Ensures srv a 83 [(69,tape),(74,z),(85,.custom rows)] h t := by
  intro b
  let m := frame a b [(69,tape),(74,z),(85,.custom rows)] h
  let p := site srv 83 m 2 86
  have jump : follow srv.vm 83 m 3 = resume 88 95
      (srv.plain 25 [.custom rows,a.targets.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem first_residual {x : Cell X} {u : H}
    (op : srv.read 26 [a.weights.cell] h = some (x,u))
    (tail : Ensures srv a 90 (seed tape z rows value x) u t) :
    Ensures srv a 88 [(69,tape),(74,z),(85,.custom rows),(95,value)] h t := by
  intro b
  let m := frame a b [(69,tape),(74,z),(85,.custom rows),(95,value)] h
  let p := site srv 88 m 1 89
  have jump : follow srv.vm 88 m 2 = resume 90 101 (srv.plain 26 [a.weights.cell] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first_loop
    (tail : Ensures srv a 99 (running a 0 a.root (seed tape z rows value residual)) h t) :
    Ensures srv a 90 (seed tape z rows value residual) h t := by
  intro b
  refine (along (next := 99) 6 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
