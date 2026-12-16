module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceState

@[expose] public section
/-! Exact nonce exhaustion after an adaptive state and seed draw on the
same oracle. The retained event can inspect both the state and the seed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceLaw
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestNonceScope (Safe untouched)
open WhirHonestQueryState (State collectState)
open WhirHonestPhaseReplay (collect)
open WhirGroundQueries (answer seedProgram seed_keys nonce unchanged seed_separate
  follow exhausted failed)
open WhirJointQueries (Seed seedPhase)
open WhirLogSelection (seen)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
open WhirSharedMachine (shared)
open WhirPowRetries (cycle pending)
open MeasureTheory
noncomputable section

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)

def draw := collect p (fun a => seedProgram (tr a))

private theorem result (w : World) :
    answer (draw p tr) w = (answer p w,(seedPhase (tr (answer p w)) w).run.1) := by
  unfold draw collect answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  rfl

private theorem inputs (w : World) :
    keys (path (draw p tr) w) = keys (path p w) ++ keys (path (seedProgram (tr (answer p w))) w) := by
  simp only [draw,collect,path,answer,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil,keys,List.filterMap_append]

theorem conditional (ok : Safe p) (keep : A → Seed → Prop)
    (b : ℕ) (grind : b = 17 ∨ b = 18) (q : ℕ) (fit : q ≤ 2^64) :
    law {w | keep (answer p w) (seedPhase (tr (answer p w)) w).run.1 ∧
      w ∈ exhausted b (tr (answer p w)) q} =
    law {w | keep (answer p w) (seedPhase (tr (answer p w)) w).run.1} *
      WhirPowRetries.miss b ^ q := by
  let next := fun a => pending b (cycle a) q
  have eq (w : World) : w ∈ exhausted b (tr (answer p w)) q ↔
      w ∈ next (seedPhase (tr (answer p w)) w).run.1 := failed b _ q w
  suffices h : law {w | keep (answer (draw p tr) w).1 (answer (draw p tr) w).2 ∧
      w ∈ next (answer (draw p tr) w).2} =
      law {w | keep (answer (draw p tr) w).1 (answer (draw p tr) w).2} *
        WhirPowRetries.miss b ^ q by
    simpa only [result,eq] using h
  apply follow (draw p tr) (fun z => keep z.1 z.2) (fun z => next z.2)
  intro w _
  let a := (answer (draw p tr) w).2
  let l := path (draw p tr) w
  have len : a.1.length = 32 := by
    unfold a
    rw [result]
    exact challenge_length w (tr (answer p w)) (utf8 "WHIR PoW seed v1") 32
  have same (v : World) (i : ℕ) :
      sha512 (shared (OraclePosterior.override (seen l) w v)) (cycle a i) =
        sha512 (shared v) (cycle a i) := by
    rw [WhirSharedMachine.digest,WhirSharedMachine.digest]
    refine unchanged l (cycle a i) ?_ w v 64
    unfold l
    rw [inputs,seed_keys,List.mem_append,List.mem_singleton]
    exact fun h => h.elim (untouched ok w a len (nonce i))
      (seed_separate a _ len (nonce i))
  have restore : OraclePosterior.override (seen l) w ⁻¹' next a = next a := by
    ext v
    simp only [next,WhirPowRetries.pending_eq,WhirSearchSurvival.avoid,Set.mem_preimage,
      Set.mem_iInter,Set.mem_compl_iff,WhirAdaptiveInputs.pow_hit]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    rw [same]
  change MeasurableSet (next a) ∧ law (OraclePosterior.override (seen l) w ⁻¹' next a) = _
  rw [restore]
  exact ⟨by rw [show next a = _ from WhirPowRetries.pending_eq b (cycle a) q]
            exact WhirSearchSurvival.avoid_measurable _ _,
    WhirPowRetries.before_wrap b grind a q fit⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem state (transcript : State → Transcript) (retain : State → Seed → Prop)
    (bits : ℕ) (grind : bits = 17 ∨ bits = 18) (tries : ℕ) (fit : tries ≤ 2^64) :
    let current := answer (collectState u recipes space aux l fields)
    let selected := fun w => retain (current w) (seedPhase (transcript (current w)) w).run.1
    law {w | selected w ∧ w ∈ exhausted bits (transcript (current w)) tries} =
      law {w | selected w} * WhirPowRetries.miss bits ^ tries :=
  conditional _ transcript (WhirHonestNonceState.separated u recipes space aux l fields)
    retain bits grind tries fit

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceLaw
