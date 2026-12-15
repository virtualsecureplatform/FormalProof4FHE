module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget
public import FormalProof4FHE.HasteBoots.WhirGroundQueries

@[expose] public section
/-! Instantiate adaptive selection with the framed WHIR seed challenge.
Uniform exhaustion accounts for earlier probes of the very same tape,
including a transcript and difficulty chosen from those probes. -/
namespace FormalProof4FHE.HasteBoots.WhirSeededNonce
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirAdaptiveNonce (Plan grind failure lower gap)
open WhirAdaptiveNonceBudget (budget)
open WhirLogSelection (Case Trace chosen record fixed)
open WhirJointQueries (Seed seedPhase)
open WhirGroundQueries (answer seedProgram)
open WhirNonceSurvival (late)
open WhirAuxFinish (cell)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

variable {A : Type} (p : Program A) (plan : A → Plan)

def cutoff (k : ℕ) (l : Trace) := 2^(plan (chosen p l)).bits * k

theorem uniform (k : ℕ) (fit : 2^18 * k ≤ 2^64)
    (len : ∀ w, (plan (answer p w)).seed.1.length = 32) :
    gap p plan (cutoff p plan k) ≤ law (WhirRoundTail.exhausted k) := by
  rw [gap,WhirAdaptiveSearch.partition p]
  apply Finset.sum_le_sum
  intro l hl
  let a := plan (chosen p l)
  have size : 2^a.bits * k ≤ 2^64 := by
    rcases grind a with h|h <;> rw [h] <;> omega
  change WhirNonceSurvival.tail a.bits a.seed l (min (2^a.bits * k) (2^64)) ≤ _
  rw [min_eq_left size,← WhirNonceSurvival.exact a.bits a.seed l (grind a) size]
  apply measure_mono
  rintro w ⟨hw,h,_⟩
  have eq : answer p w = chosen p l := fixed p l hl w hw
  have valid : a.seed.1.length = 32 := by
    have e := len w
    rw [eq] at e
    exact e
  refine ⟨hw,?_⟩
  rcases grind a with g|g
  · rw [g] at h
    exact Or.inl ⟨a.seed,valid,h⟩
  · rw [g] at h
    exact Or.inr ⟨a.seed,valid,h⟩

theorem short : law (WhirRoundTail.exhausted 240) ≤ 1 / 2^89 :=
  WhirRoundTail.both 240 89 (by decide) (by decide +kernel)

theorem calibrated (len : ∀ w, (plan (answer p w)).seed.1.length = 32)
    (ok : budget p plan (cutoff p plan 240) ≤ 4088 / 2^92) :
    law (failure p plan) ≤ 1 / 2^80 := by
  apply WhirAdaptiveNonceBudget.risk p plan (cutoff p plan 240)
  refine (add_le_add ok ((uniform p plan 240 (by decide) len).trans short)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

variable (tr : A → Transcript) (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

def prepare : Program (A × Seed) :=
  OracleProgram.bind p fun a =>
    OracleProgram.bind (seedProgram (tr a)) fun s => .pure (a,s)

def setup (x : A × Seed) : Plan := ⟨x.2,mode x.1 x.2,pick x.1 x.2⟩

theorem prepared (w : World) :
    answer (prepare p tr) w = (answer p w,(seedPhase (tr (answer p w)) w).run.1) := by
  unfold prepare answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  rfl

def uncertified : Set World := {w |
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  w ∈ WhirForcedLifetime.uncertified
    (WhirNonceSelector.step (if mode a s then 18 else 17) (WhirPowRetries.cycle s) (pick a s))
    (.inl 0)}

theorem event :
    uncertified p tr mode pick = failure (prepare p tr) (setup mode pick) := by
  ext w
  change _ ↔ w ∈ WhirForcedLifetime.uncertified
    (setup mode pick (answer (prepare p tr) w)).machine (.inl 0)
  rw [prepared]
  rfl

theorem exact :
    law (uncertified p tr mode pick) =
      lower (prepare p tr) (setup mode pick) (fun _ => 2^64) := by
  rw [event,WhirAdaptiveNonce.exact]

theorem risk
    (ok : budget (prepare p tr) (setup mode pick)
      (cutoff (prepare p tr) (setup mode pick) 240) ≤ 4088 / 2^92) :
    law (uncertified p tr mode pick) ≤ 1 / 2^80 := by
  rw [event]
  refine calibrated _ _ ?_ ok
  intro w
  rw [prepared]
  exact challenge_length w (tr (answer p w)) (utf8 "WHIR PoW seed v1") 32

end
end FormalProof4FHE.HasteBoots.WhirSeededNonce
