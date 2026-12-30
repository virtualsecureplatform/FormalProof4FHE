module
public import FormalProof4FHE.HasteBoots.HayateQuery

@[expose] public section
/-!
# Exact query-only optima for the unit-column schedules

Hold the domains, acceptance thresholds and per-round query budgets
fixed. These are candidate schedules, with distinct transcript parameters.
No compiler, total error or serialized profile claim follows from this file.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryOptimum
open Protocol16VirtualAndQromSecurity WhirParameters LiftWhirAndGkr
open WhirClassicalRounds

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def target (pq : Bool) : ℚ := 1 / ((2 ^ (if pq then 268 else 131) : ℕ) : ℚ)

def minimum (pq : Bool) (beta : ℕ) :=
  (if pq then [566,250,168,124,105,85,78] else [277,122,82,61,52,42,38]).getD (beta-1) 0

def scaled (pq : Bool) (base beta : ℕ) :=
  let t := minimum pq base
  if base = beta then t else max 1 ((t * base * 11 + beta * 10 - 1) / (beta * 10))

def schedule (p : Protocol16BlowupProfile) (pq lift : Bool) :=
  let pair := if pq then p.pq128Schedules else p.classicalSchedules
  if lift then pair.1 else pair.2

def proposal (s : WhirSchedule) (pq keepScaling : Bool) : WhirSchedule :=
  let count := if keepScaling then scaled pq s.logBlowup else minimum pq
  { s with queries := (List.range s.numRounds).map fun i => count (s.roundLogInvRate i) }

theorem exact_powers (pq : Bool) (j : Fin 7) :
    let beta := j.val + 1
    let a := round7AgreementUpper beta
    let m := minimum pq beta
    0 < a ∧ a < 1 ∧ 0 < m ∧ a ^ m ≤ target pq ∧ target pq < a ^ (m-1) := by
  revert j; cases pq <;> decide +kernel

theorem least (pq : Bool) (j : Fin 7) (t : ℕ) :
    round7AgreementUpper (j.val+1) ^ t ≤ target pq ↔ minimum pq (j.val+1) ≤ t := by
  obtain ⟨h0,h1,_,ok,fail⟩ := exact_powers pq j
  constructor
  · intro h
    by_contra! small
    exact (not_lt.mpr ((pow_le_pow_of_le_one h0.le h1.le
      (show t ≤ minimum pq (j.val+1) - 1 by omega)).trans h)) fail
  · exact fun h => (pow_le_pow_of_le_one h0.le h1.le h).trans ok

theorem schedules (p : Protocol16BlowupProfile) (pq lift keepScaling : Bool) :
    let s := schedule p pq lift
    let candidate := proposal s pq keepScaling
    candidate.queries.length = s.numRounds ∧
    ∀ i : Fin s.numRounds,
      1 ≤ s.roundLogInvRate i ∧ s.roundLogInvRate i ≤ 7 ∧
      minimum pq (s.roundLogInvRate i) ≤ draws candidate i ∧
      draws candidate i ≤ draws s i ∧
      (i.val = 0 ∨ keepScaling = false → draws candidate i = minimum pq (s.roundLogInvRate i)) := by
  cases p <;> cases pq <;> cases lift <;> cases keepScaling <;> decide +kernel

theorem budget (p : Protocol16BlowupProfile) (pq lift keepScaling : Bool)
    (i : Fin (schedule p pq lift).numRounds) :
    HayateQuery.budget (proposal (schedule p pq lift) pq keepScaling) i ≤ target pq := by
  obtain ⟨lo,hi,h,_⟩ := (schedules p pq lift keepScaling).2 i
  let beta := (schedule p pq lift).roundLogInvRate i
  have e : beta - 1 + 1 = beta := Nat.sub_add_cancel lo
  have iff := least pq ⟨beta - 1,by unfold beta; omega⟩
    (draws (proposal (schedule p pq lift) pq keepScaling) i)
  simp only [e] at iff
  exact iff.mpr h

end FormalProof4FHE.HasteBoots.HayateQueryOptimum
