module
public import FormalProof4FHE.HasteBoots.HayateSwitchFramePoints

@[expose] public section
/-! The last call is Iterator::all on the degree range. Prove the
five captures of its predicate, the actual range operand, and the
returned bit and state after the remaining conditional drops. -/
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

def extent (d : Cell X) : Cell X := .pair (.word 0) d

def Bundle.capture (q : Bundle X) (a : Args X) (i : Nat) : Cell X :=
  .data 0 fun
    | 0 => a.last.cell
    | 1 => (a.stage i).cell
    | 2 => q.points.cell
    | 3 => .custom q.ids
    | 4 => q.values.cell
    | _ => .empty

theorem final_all (ok : Active srv a 205 (q.final a i) h t) :
    ∃ y, srv.modify 51 (extent (srv.global 0)) [q.capture a i] h =
      some (.flag true,y,t) := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (q.final a i) h
  let p := before srv.vm 205 m
  have jump : follow srv.vm 205 m 1 = resume 210 0
      (srv.update 51 242 [p.slots 243] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  have result : x = .flag true ∧ u = t := Cleanup.endpoints.2.2 _ _ more
  obtain ⟨rfl,rfl⟩ := result
  have ran : p.slots 242 = extent (srv.global 0) := by
    apply congrArg (Cell.data 0)
    funext j
    match j with
    | 0 | 1 | _+2 => rfl
  have cap : p.slots 243 = q.capture a i := by
    apply congrArg (Cell.data 0)
    funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  rw [ran,cap] at eq
  exact ⟨y,eq⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
