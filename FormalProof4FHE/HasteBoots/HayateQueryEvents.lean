module
public import FormalProof4FHE.HasteBoots.HayateQueryLog
public import FormalProof4FHE.HasteBoots.HayateFull

@[expose] public section
/-!
# A query budget for successful runs only

A verifier may use an arbitrary fixed finite number of scheduled
steps. The bound on its calls is required only when it accepts.
The simulated verifier rejects an unfinished execution. It has
the same accepted claim events even on worlds outside the finite
prefix used by the probability calculation.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryEvents

open InputIndexedOracle (World)
open HayateXofReader (Verifier run)
open HayateFiniteRead (Finishes)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateQueryLog (count)
open HayateQueryRun (machine start position complete finished)
open HayateFull (Integrity probability loss)
open HayateCircuit (Claim)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

variable {m k l : ℕ} {S Z C B : Type} (v : Verifier m S) (steps n : ℕ)
    (init : Z → S) (verify : S → Prop)

def Within :=
  ∀ world input, verify (run v world (init input) steps) → count v world (init input) steps ≤ n

def decision (r : ℕ × S) := r.1 = steps ∧ verify r.2

theorem done {w : World} {s : S} (ok : decision steps verify (position v steps w s n)) :
    count v w s steps ≤ n ∧ position v steps w s n = (steps,run v w s steps) ∧
      verify (run v w s steps) := by
  have small := (complete v steps w s n).mp ok.1
  have eq := (finished v steps w s n small).1
  rw [eq] at ok
  exact ⟨small,eq,ok.2⟩

section
variable (cap : Within v steps n init verify)
include cap

theorem yes (w : World) (z : Z) (h : verify (run v w (init z) steps)) :
    decision steps verify (position v steps w (init z) n) ∧
    position v steps w (init z) n = (steps,run v w (init z) steps) := by
  have eq := (finished v steps w (init z) n (cap w z h)).1
  rw [eq]
  exact ⟨⟨rfl,h⟩,rfl⟩

theorem finite (c : S → C) (ok : Finishes v steps init verify c) :
    Finishes (machine v steps) n (start v steps ∘ init) (decision steps verify)
      (c ∘ Prod.snd) := by
  intro world input _ pass
  obtain ⟨_,eq,accept⟩ := done v steps n verify (w := world) (s := init input) pass
  obtain ⟨j,h⟩ := ok world input accept
  refine ⟨j,fun y close => ?_⟩
  obtain ⟨val,same⟩ := h y close
  obtain ⟨good,next⟩ := yes v steps n init verify cap y input val
  refine ⟨good,?_⟩
  change c (position v steps y (init input) n).2 =
    c (position v steps world (init input) n).2
  rw [next,eq]
  exact same
end

variable [Fintype B] [DecidableEq B] (p : Circuit m l B) (q : ℕ)
    (initial : Work (D m) (X m) B → S)
    (bound : Within v steps n initial verify)
include bound

theorem event (c : S → C) (bad : C → Prop) :
    probability (machine v steps) n p q (start v steps ∘ initial)
      (decision steps verify) (c ∘ Prod.snd) bad =
      probability v steps p q initial verify c bad := by
  unfold probability
  have same : loss (machine v steps) n (start v steps ∘ initial)
      (decision steps verify) (c ∘ Prod.snd) bad = loss v steps initial verify c bad := by
    funext w input
    apply propext
    change (decision steps verify (position v steps w (initial input) n) ∧
      bad (c (position v steps w (initial input) n).2)) ↔ _
    constructor
    · rintro ⟨h,err⟩
      obtain ⟨_,eq,ok⟩ := done v steps n verify h
      rw [eq] at err
      exact ⟨ok,err⟩
    rintro ⟨ok,err⟩
    obtain ⟨h,eq⟩ := yes v steps n initial verify bound w input ok
    refine ⟨h,?_⟩
    rw [eq]
    exact err
  rw [same]

theorem transfer (c : S → Claim k)
    (secure : Integrity (machine v steps) n p q (start v steps ∘ initial)
      (decision steps verify) (c ∘ Prod.snd)) :
    Integrity v steps p q initial verify c := by
  unfold Integrity at secure
  rw [event v steps n verify p q initial bound,event v steps n verify p q initial bound] at secure
  exact secure

end
end FormalProof4FHE.HasteBoots.HayateQueryEvents
