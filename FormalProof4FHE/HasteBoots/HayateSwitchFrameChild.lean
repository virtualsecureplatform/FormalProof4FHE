module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameWeights

@[expose] public section
/-! The second iterator reads the current round and stage together.
The option at slot 122 comes from the real stage slice at i+1. The same
option controls the transcript branch and the final decision. -/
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


structure Carry (X : Type) where
  root : X
  tape : Cell X
  points : Cell X
  rows : X
  value : Cell X
  residual : Cell X

def Carry.live (s : Carry X) (a : Args X) (i : Nat) :=
  running a i (.custom s.root) (seed s.tape s.points s.rows s.value s.residual)

def Carry.used (s : Carry X) (a : Args X) (i : Nat) : Live X :=
  (119,.word i)::(120,(a.stage i).cell)::(121,(a.round i).cell)::s.live a (i+1)

def Carry.child (s : Carry X) (a : Args X) (i : Nat) (child : Cell X) : Live X :=
  (122,child)::s.used a i

variable {i : Nat} {s : Carry X}

theorem second_item (ok : Active srv a 99 (s.live a i) h t) (lt : i < a.limit) :
    Active srv a 102 ((115,Cell.present (a.item i))::s.live a (i+1)) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (s.live a i) h
  let v := before srv.vm 99 m
  have step : follow srv.vm 99 m 1 = resume 100 115 (moveNext v 114) := by rfl
  have here : v.slots 114 = .iter a.limit a.item i := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_left lt] at step
  let w := (v.write 114 (.iter a.limit a.item (i+1))).write 115 (.present (a.item i))
  have enter : accepts srv.vm 100 w t := (redirect 1 step).mp run
  have more : accepts srv.vm 102 (after srv.vm 100 w 1) t := (along 1 rfl).mp enter
  exact retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_index
    (ok : Active srv a 102 ((115,Cell.present (a.item i))::s.live a (i+1)) h t)
    (fit : i+1 < 2^64) :
    Active srv a 106 (s.child a i
      (if i+1 < a.links+1 then .present (a.stage (i+1)).cell else .absent)) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((115,Cell.present (a.item i))::s.live a (i+1)) h
  have enter : accepts srv.vm 106 (after srv.vm 102 m 2) t := (along 2 rfl).mp run
  apply retain enter ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
  have actual : (after srv.vm 102 m 2).slots 122 = if (i+1)%2^64 < a.links+1
      then .present (a.stage ((i+1)%2^64)).cell else .absent := rfl
  rw [Nat.mod_eq_of_lt fit] at actual
  exact ⟨actual,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_more (ok : Active srv a 99 (s.live a i) h t) (lt : i < a.limit)
    (fit : i+1 < 2^64) (child : i < a.links) :
    Active srv a 108 (s.child a i (.present (a.stage (i+1)).cell)) h t := by
  have current := child_index (second_item ok lt) fit
  rw [ite_eq_left (Nat.succ_lt_succ child)] at current
  obtain ⟨b,run⟩ := current
  let m := frame a b (s.child a i (.present (a.stage (i+1)).cell)) h
  have enter : accepts srv.vm 108 (after srv.vm 106 m 1) t := (along 1 rfl).mp run
  exact retain enter ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_last (ok : Active srv a 99 (s.live a i) h t) (lt : i < a.limit)
    (fit : i+1 < 2^64) (last : i = a.links) :
    Active srv a 109 (s.child a i .absent) h t := by
  have current := child_index (second_item ok lt) fit
  rw [ite_eq_right (by omega : ¬ i+1 < a.links+1)] at current
  obtain ⟨b,run⟩ := current
  let m := frame a b (s.child a i .absent) h
  have enter : accepts srv.vm 109 (after srv.vm 106 m 1) t := (along 1 rfl).mp run
  exact retain enter ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
