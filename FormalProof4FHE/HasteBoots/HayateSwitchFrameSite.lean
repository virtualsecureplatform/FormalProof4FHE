module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLive

@[expose] public section
/-! A successful release call has returned a value. Expose the
exact operands and state of the call without assuming it terminates. -/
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
variable {pc dest next id k len : Nat} {m v : Locals X H} {xs : List (Cell X)}


theorem can_continue (run : accepts srv.vm pc m t) (len : Nat) :
    (machine srv.vm).reaches verify (follow srv.vm pc m len) (.flag true) t :=
  (Machine.advance _ len).mp run

theorem cannot_stop :
    ¬ (machine srv.vm).reaches verify .stopped (.flag true) t := by
  rintro ⟨n,eq⟩
  have h : (machine srv.vm).run verify .stopped n = .stopped := by
    clear eq
    induction n with
    | zero => rfl
    | succ i ih => rw [Machine.run,ih]; rfl
  rw [h] at eq
  contradiction

theorem read_out (run : accepts srv.vm pc m t)
    (jump : follow srv.vm pc m len = resume next dest (srv.plain id xs v)) :
    ∃ x h', srv.read id xs v.state = some (x,h') ∧
      accepts srv.vm next (applyRead v dest x h') t := by
  cases call : srv.read id xs v.state with
  | none =>
    have active := can_continue run len
    rw [jump,plain,call] at active
    exact False.elim (cannot_stop (srv := srv) active)
  | some y =>
    obtain ⟨x,h'⟩ := y
    exact ⟨x,h',rfl,(plain_step srv jump call).mp run⟩

theorem write_out (run : accepts srv.vm pc m t)
    (jump : follow srv.vm pc m len = resume next dest (srv.update id k xs v)) :
    ∃ x y h', srv.modify id (v.slots k) xs v.state = some (x,y,h') ∧
      accepts srv.vm next (applyWrite v dest k x y h') t := by
  cases call : srv.modify id (v.slots k) xs v.state with
  | none =>
    have active := can_continue run len
    rw [jump,update,call] at active
    exact False.elim (cannot_stop (srv := srv) active)
  | some y =>
    obtain ⟨x,y,h'⟩ := y
    exact ⟨x,y,h',rfl,(write_step srv jump call).mp run⟩

def site (srv : Service X H) (pc : Nat) (m : Locals X H) (n endPC : Nat) :=
  before srv.vm endPC (after srv.vm pc m n)

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
