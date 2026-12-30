module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFinal

@[expose] public section
/-! A true final predicate really returns through the release drop
ladder. All three flags have their derived values at this point. -/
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

theorem final_all {y : Cell X}
    (op : srv.modify 51 (extent (srv.global 0)) [q.capture a i] h = some (.flag true,y,t)) :
    Ensures srv a 205 (q.final a i) h t := by
  intro b
  let m := frame a b (protect 205 (q.final a i)) h
  let p := before srv.vm 205 m
  have jump : follow srv.vm 205 m 1 = resume 210 0
      (srv.update 51 242 [p.slots 243] p) := by rfl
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
  rw [cap] at jump
  rw [← ran] at op
  refine (write_step srv jump op).mpr ?_
  exact ⟨10,rfl⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
