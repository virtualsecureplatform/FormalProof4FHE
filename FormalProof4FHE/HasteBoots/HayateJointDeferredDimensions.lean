module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredBegin
public import FormalProof4FHE.HasteBoots.HayateJointGuard

@[expose] public section
/-! Reject a wrong sumcheck length or target length before
directory resolution. The second test also covers arithmetic overflow. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Deferred

theorem guard_false {c : Code X H} {s : Site X H} {h : H} {k : Nat} {live : Live X}
    {test : Prop} (bad n : Nat) (flag : Bool) (eq : flag = false ↔ test)
    (step : ∀ b, c.run s b n =
      .atBlock (if flag then bad else k) (c.atSite s b n))
    (yes : ∀ b, (Site.mk k live h).holds (c.atSite s b n))
    (no : ∀ b, (c.atSite s b n).state = h)
    (fail : fails c ⟨bad,[],h⟩) : guard c s test ⟨k,live,h⟩ := by
  have split := Code.branch (c := c) (s := s) (condition := flag)
    (yes := ⟨bad,[],h⟩) (no := ⟨k,live,h⟩) n step (fun b => ⟨no b,trivial⟩) yes
  refine ⟨fun active => split.2 ?_,fun inactive => fail_before (split.1 ?_) fail⟩
  · simp [eq.mpr active]
  · cases h : flag
    · exact (inactive (eq.mp h)).elim
    rfl

variable (srv : Service X H) (a : Job X) (h : H) (p t : Cell X)
    (u : Initial X) (d : Nat)


theorem rounds :
    guard (program srv) ⟨22,u.testing t d,h⟩ (u.a.rounds.len = d)
      ⟨28,u.testing t d,h⟩ :=
  guard_false 27 2 (decide (u.a.rounds.len ≠ d)) (by simp) (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ => rfl) (err srv h _ _ 8 (fun _ => ⟨_,rfl⟩))

theorem matched (n m : Nat) :
    mismatch (.present (.word n) : Cell X) (.present (.word m)) = false ↔ n = m := by
  change decide (n ≠ m) = false ↔ _
  simp

theorem same_total (n k : Nat) (get : Nat → Cell X) :
    mismatch (.present (.word n)) (count k get) = false ↔ count k get = .present (.word n) := by
  unfold count
  cases total 0 (List.ofFn fun j : Fin k => get j) with
  | none =>
    change true = false ↔ Cell.absent (X := X) = _
    simp [Cell.absent,Cell.present]
  | some m =>
    rw [matched]
    constructor
    · rintro rfl; rfl
    intro e
    have e' := congrArg (fun x : Cell X => x.field 0) e
    exact (Cell.word.inj e').symm

theorem targets :
    guard (program srv) ⟨28,u.testing t d,h⟩ (u.total = .present (.word u.a.targets.len))
      ⟨35,u.sized t d,h⟩ :=
  guard_false 34 3 (mismatch (.present (.word u.a.targets.len)) u.total)
    (same_total _ _ _) (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)
    (err srv h _ _ 8 (fun _ => ⟨_,rfl⟩))

theorem dimensions :
    guard (program srv) ⟨22,u.testing t d,h⟩
      (u.a.rounds.len = d ∧ u.total = .present (.word u.a.targets.len))
      ⟨35,u.sized t d,h⟩ :=
  (rounds srv h t u d).trans (targets srv h t u d)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
