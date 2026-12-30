module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! Recover both branches of the child lookup in the second iterator.
The bound on the next offset prevents the release increment from wrapping. -/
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
variable {i : Nat} {s : Carry X}

theorem second_item
    (lt : i < a.limit)
    (tail : Ensures srv a 102 ((115,Cell.present (a.item i))::s.live a (i+1)) h t) :
    Ensures srv a 99 (s.live a i) h t := by
  intro b
  let m := frame a b (s.live a i) h
  let v := before srv.vm 99 m
  have step : follow srv.vm 99 m 1 = resume 100 115 (moveNext v 114) := by rfl
  have here : v.slots 114 = .iter a.limit a.item i := rfl
  rw [moveNext,here] at step
  dsimp only at step
  rw [ite_eq_left lt] at step
  refine (redirect 1 step).mpr ?_
  refine (along (next := 102) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_index (fit : i+1 < 2^64)
    (tail : Ensures srv a 106 (s.child a i
      (if i+1 < a.links+1 then .present (a.stage (i+1)).cell else .absent)) h t) :
    Ensures srv a 102 ((115,.present (a.item i))::s.live a (i+1)) h t := by
  intro b
  let m := frame a b ((115,.present (a.item i))::s.live a (i+1)) h
  refine (along (next := 106) 2 rfl).mpr ?_
  apply resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
  have actual : (after srv.vm 102 m 2).slots 122 = if (i+1)%2^64 < a.links+1
      then .present (a.stage ((i+1)%2^64)).cell else .absent := rfl
  rw [Nat.mod_eq_of_lt fit] at actual
  exact ⟨actual,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_more (lt : i < a.limit) (fit : i+1 < 2^64) (child : i < a.links)
    (tail : Ensures srv a 108 (s.nonfinal a i) h t) :
    Ensures srv a 99 (s.live a i) h t := by
  apply second_item lt
  apply child_index fit
  rw [ite_eq_left (Nat.succ_lt_succ child)]
  intro b
  refine (along (next := 108) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_last (lt : i < a.limit) (fit : i+1 < 2^64) (last : i = a.links)
    (tail : Ensures srv a 109 (s.child a i .absent) h t) :
    Ensures srv a 99 (s.live a i) h t := by
  apply second_item lt
  apply child_index fit
  rw [ite_eq_right (by omega : ¬ i+1 < a.links+1)]
  intro b
  refine (along (next := 109) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
