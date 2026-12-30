module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFront

@[expose] public section
/-! The pre-loop tests preserve all input slots and the first and
last stage references. Each failure jumps to a false return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 260000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (h : H) (m : Locals X H) (t : H)

def cut (pc : Nat) (m : Locals X H) (n : Nat) := restore a (after vm pc (restore a m) n)

theorem weights :
    accepts vm 12 (restore a m) t ↔ a.weights.len = (a.stage 0).width ∧
      accepts vm 20 (cut vm a 12 m 3) t := by
  have ok : Fixed a (after vm 12 (restore a m) 3) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold cut
  rw [ok.id]
  exact checked (no := 19) 3 rfl (rejects 3 rfl)

theorem rounds :
    accepts vm 20 (restore a m) t ↔ a.size = a.links+1 ∧
      accepts vm 26 (cut vm a 20 m 3) t := by
  have ok : Fixed a (after vm 20 (restore a m) 3) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold cut
  rw [ok.id]
  exact checked (no := 25) 3 rfl (rejects 3 rfl)

theorem roots :
    accepts vm 26 (restore a m) t ↔ a.roots.len = (a.links+1+2^64-1) % 2^64 ∧
      accepts vm 32 (cut vm a 26 m 3) t := by
  have ok : Fixed a (after vm 26 (restore a m) 3) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold cut
  rw [ok.id]
  exact checked (no := 31) 3 rfl (rejects 3 rfl)

theorem finalTable :
    accepts vm 32 (restore a m) t ↔ a.last.len = (a.stage a.links).width ∧
      accepts vm 36 (cut vm a 32 m 2) t := by
  have ok : Fixed a (after vm 32 (restore a m) 2) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold cut
  rw [ok.id]
  exact checked (no := 35) 2 rfl (rejects 3 rfl)

def entry :=
  let b := m12 vm a h
  let c := after vm 12 (restore a b) 3
  let d := after vm 20 (restore a c) 3
  let e := after vm 26 (restore a d) 3
  cut vm a 32 e 2

theorem initial :
    accepts vm 0 (start a h) t ↔
      a.targets.len = (a.stage 0).rows ∧ a.weights.len = (a.stage 0).width ∧
      a.size = a.links+1 ∧ a.roots.len = (a.links+1+2^64-1) % 2^64 ∧
      a.last.len = (a.stage a.links).width ∧ accepts vm 36 (entry vm a h) t := by
  let b := m12 vm a h
  let c := after vm 12 (restore a b) 3
  let d := after vm 20 (restore a c) 3
  let e := after vm 26 (restore a d) 3
  have rootEq : accepts vm 12 b t ↔ accepts vm 12 (restore a b) t := by
    have ok : Fixed a b := saved vm a h
    rw [ok.id]
  refine (checked 6 (target_check vm a h) (fail_11 _ _ t)).trans (and_congr Iff.rfl ?_)
  refine (rootEq.trans (weights vm a b t)).trans (and_congr Iff.rfl ?_)
  refine (rounds vm a c t).trans (and_congr Iff.rfl ?_)
  refine (roots vm a d t).trans (and_congr Iff.rfl ?_)
  exact finalTable vm a e t

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
