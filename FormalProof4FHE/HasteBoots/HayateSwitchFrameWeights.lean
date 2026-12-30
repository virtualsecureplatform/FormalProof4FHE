module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameStart

@[expose] public section
/-! The release calls for the initial equality weights, dot
product and residual read the original targets and prepared slice. The
second enumeration starts with the public root. -/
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
variable {tape z value residual : Cell X} {γ : Slice X} {rows : X}

theorem first_eq (ok : Active srv a 79 [(69,tape),(74,z),(90,γ.cell)] h t) :
    ∃ x u, srv.read 24 [γ.cell] h = some (x,u) ∧
      Active srv a 83 [(69,tape),(74,z),(85,x)] u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(69,tape),(74,z),(90,γ.cell)] h
  let p := site srv 79 m 1 81
  have jump : follow srv.vm 79 m 2 = resume 83 85 (srv.plain 24 [γ.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,trivial⟩⟩

theorem first_dot (ok : Active srv a 83 [(69,tape),(74,z),(85,.custom rows)] h t) :
    ∃ x u, srv.read 25 [.custom rows,a.targets.cell] h = some (x,u) ∧
      Active srv a 88 [(69,tape),(74,z),(85,.custom rows),(95,x)] u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(69,tape),(74,z),(85,.custom rows)] h
  let p := site srv 83 m 2 86
  have jump : follow srv.vm 83 m 3 = resume 88 95
      (srv.plain 25 [.custom rows,a.targets.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

def seed (tape z : Cell X) (rows : X) (value residual : Cell X) : Live X :=
  [(69,tape),(74,z),(85,.custom rows),(95,value),(101,residual)]

theorem first_residual
    (ok : Active srv a 88 [(69,tape),(74,z),(85,.custom rows),(95,value)] h t) :
    ∃ x u, srv.read 26 [a.weights.cell] h = some (x,u) ∧
      Active srv a 90 (seed tape z rows value x) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b [(69,tape),(74,z),(85,.custom rows),(95,value)] h
  let p := site srv 88 m 1 89
  have jump : follow srv.vm 88 m 2 = resume 90 101 (srv.plain 26 [a.weights.cell] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def running (a : Args X) (i : Nat) (root : Cell X) (state : Live X) : Live X :=
  (114,.iter a.limit a.item i)::(105,root)::state

theorem first_loop (ok : Active srv a 90 (seed tape z rows value residual) h t) :
    Active srv a 99 (running a 0 a.root (seed tape z rows value residual)) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (seed tape z rows value residual) h
  have more : accepts srv.vm 99 (after srv.vm 90 m 6) t := (along 6 rfl).mp run
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
