module
public import FormalProof4FHE.HasteBoots.HayateQueryOptimum

@[expose] public section
/-!
# Joint query schedules at the original Protocol 16 round error bounds

Keep both early draws fixed. The two roles share a common prefix. The
pointwise optima alone need not fit the combined error budget.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryOptimum
open Protocol16VirtualAndQromSecurity WhirParameters LiftWhirAndGkr WhirClassicalRounds
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

def late : Protocol16BlowupProfile → Bool → ℕ × ℕ
  | .b2_unitCol, false => (83,52)
  | .b4_unitCol, false => (63,43)
  | .b8_unitCol, false => (53,39)
  | .b2_unitCol, true => (171,107)
  | .b4_unitCol, true => (126,86)
  | .b8_unitCol, true => (105,79)

def refined (p : Protocol16BlowupProfile) (pq lift : Bool) :=
  let s := schedule p pq lift
  let uv := late p pq
  { s with queries := s.queries.take 2 ++ [uv.1] ++ if lift then [uv.2] else [] }

theorem refined_queries (p : Protocol16BlowupProfile) (pq lift : Bool) :
    let s := refined p pq lift
    s.queries.length = s.numRounds ∧ ∀ i : Fin s.numRounds,
      draws s i ≤ draws (schedule p pq lift) i ∧ HayateQuery.budget s i ≤ target pq := by
  cases p <;> cases pq <;> cases lift <;> decide +kernel

def combined (p : Protocol16BlowupProfile) (pq : Bool) (k : ℕ) :=
  protocol16FusedBatchRbrError (refined p pq true) (refined p pq false)
    (if pq then 6 else 3) (if pq then 8 else 4) (if pq then goldExt6Size else goldExt4Size) k

def bits (p : Protocol16BlowupProfile) (pq : Bool) :=
  if pq then match p with
    | .b8_unitCol => 266
    | _ => 270
  else 129

def extra (pq : Bool) : ℚ := if pq then 0 else WhirCandidateLedger.extra

theorem endpoints (p : Protocol16BlowupProfile) (pq : Bool) :
    0 ≤ combined p pq 0 ∧ combined p pq 1024 + extra pq ≤ 1 / ((2 ^ bits p pq : ℕ) : ℚ) := by
  cases p <;> cases pq <;> decide +kernel

theorem combined_bound (p : Protocol16BlowupProfile) (pq : Bool) {k : ℕ} (hk : k ≤ 1024) :
    0 ≤ combined p pq k ∧ combined p pq k + extra pq ≤ 1 / ((2 ^ bits p pq : ℕ) : ℚ) := by
  have mono : Monotone (combined p pq) := fun _ _ le =>
    protocol16FusedBatch_mono_K _ _ _ _ _ le
  exact ⟨(endpoints p pq).1.trans (mono (Nat.zero_le _)),
    (add_le_add_left (mono hk) _).trans (endpoints p pq).2⟩

end FormalProof4FHE.HasteBoots.HayateQueryOptimum
