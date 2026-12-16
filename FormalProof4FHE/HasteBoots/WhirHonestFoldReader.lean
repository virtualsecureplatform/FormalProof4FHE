module
public import FormalProof4FHE.HasteBoots.WhirHonestStagePrefix
public import FormalProof4FHE.HasteBoots.WhirAdaptiveJoint
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar

@[expose] public section
/-! Select the row and DEEP tests from an earlier transcript prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldReader
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirRowSearch (streamKey)
open WhirGoldFour (K)
open WhirSharedMachine (shared history)
open WhirAdaptiveMemory (Available cost)
open WhirOtp (Memory)
open WhirGamma (completed)
open scoped Classical
noncomputable section

variable {X V S R : Type} {pr : Digest}

structure Reader (pr : Digest) (X : Type) where
  read : Input → ℕ → Input → World → Execution X
  replay : ∀ tag f key, Replayable (read tag f key)
  safe : ∀ tag f key w, CausalStreamExposure.seen (read tag f key w).run.2 (streamKey pr tag key) = false

def Known (r : Reader pr X) (w : World) (pre : Input) (x : X) :=
  ∀ tag ∈ WhirHonestStagePrefix.labels, ∀ key : Input, pre <+: key →
    ∃ n, ∀ f ≥ n, (r.read tag f key w).run.1 = x

private theorem append (l t : List Observation) (key : Input) :
    CausalStreamExposure.seen (l ++ t) key =
      (CausalStreamExposure.seen l key || CausalStreamExposure.seen t key) := by
  simp [CausalStreamExposure.seen]

variable (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (profile ctx : Digest) (index : ℕ) {g : ℕ} (cfg : WhirOodBinding.Config 15 2 13 106 g)

theorem protect (r : Reader profile X) (tag : Input) (label : tag ∈ WhirHonestStagePrefix.labels)
    (inspect : X → ℕ → Input → World → Execution V)
    (replay : ∀ x f key, Replayable (inspect x f key))
    (safe : ∀ x f key w, CausalStreamExposure.seen (inspect x f key w).run.2
      (streamKey profile tag key) = false)
    (test : X → Input → V → Memory → K → Prop) (E : ℕ)
    (small : ∀ x key v a, (univ.filter (test x key v a)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ cost q E ∧
      ∀ u ∉ exc, ∀ pre x, Known r u pre x →
        ∀ key post z, pre <+: key →
        completed profile tag key post z (shared u) (history step q start u).2 →
        ∀ v, (∃ n, ∀ f ≥ n, (inspect x f key u).run.1 = v) →
        ∀ a, Available step start q profile ctx index cfg u key a → ¬ test x key v a z := by
  let both (f : ℕ) (key : Input) (w : World) : Execution (X × V) := do
    let x ← r.read tag f key w
    let v ← inspect x f key w
    return (x,v)
  have rb (f key) : Replayable (both f key) :=
    bind_replay (r.replay tag f key) (fun x =>
      bind_replay (replay x f key) (fun _ => pure_replay _))
  have sb (f key w) : CausalStreamExposure.seen (both f key w).run.2 (streamKey profile tag key) = false := by
    simp only [both,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil,
      append,r.safe,safe,Bool.false_or]
  obtain ⟨e,se,he⟩ := WhirAdaptiveMemory.protect step start q profile ctx index cfg tag both rb sb
    (fun key v => test v.1 key v.2) E (fun _ _ _ => small _ _ _ _)
  refine ⟨e,se,?_⟩
  rintro u out pre x known key post z sub done v ⟨n,stable⟩
  apply he u out key post z done (x,v)
  obtain ⟨m,hm⟩ := known tag label key sub
  refine ⟨max m n,fun f hf => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hf
  simp only [both,ObservationReplay.run_bind,hm f a,stable f b,CanonicalTranscriptSampler.run_pure]

open WhirHonestAdaptiveScalar (probe)
open WhirPriorScalars (Request View scan Ready stop)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirHonestAdaptiveStage (Fresh)

variable {n : ℕ} (pick : OracleProgram.Program X) (plan : X → Fin n → Request)

theorem replayProbe (key : Input) : Replayable (probe pick q key) :=
  WhirHonestAdaptiveScalar.replayable pick q key

def selected : Reader profile (X × View n) where
  read tag f key u := do
    let x ← probe pick q (streamKey profile tag key) u
    let v ← scan profile f key (plan x) u
    return (x,v)
  replay tag f key := bind_replay (replayProbe q pick _)
    (fun x => bind_replay (WhirPriorScalars.scan_replay profile f key (plan x)) (fun _ => pure_replay _))
  safe := by
    intro tag f key u
    have safe (k) : CausalStreamExposure.seen (probe pick q k u).run.2 k = false :=
      WhirStoppedCache.safe OracleProgramMachine.step pick q k u
    simp only [ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil,
      append,safe,WhirPriorScalars.scan_safe,Bool.false_or]

theorem known (u : World) (pre : Input) (v : View n)
    (le : (path pick u).length ≤ q) (head : pre.head? = some 0)
    (fresh : ∀ tag ∈ WhirHonestStagePrefix.labels, Fresh pick profile tag u)
    (fits : ∀ i, stop profile (plan (answer pick u) i) ≤ pre.length)
    (ready : Ready profile pre (plan (answer pick u)) u v) :
    Known (selected q profile pick plan) u pre (answer pick u,v) := by
  intro tag label key sub
  have front : key.head? = some 0 := by
    obtain ⟨tail,rfl⟩ := sub
    cases pre with
    | nil => cases head
    | cons => exact head
  have after : Ready profile key (plan (answer pick u)) u v := by
    intro i
    have h := ready i
    rw [ite_eq_left (fits i)] at h
    rw [ite_eq_left ((fits i).trans sub.length_le)]
    obtain ⟨tail,rfl⟩ := sub
    rw [List.take_append_of_le_length (le_trans (Nat.le_add_right _ _) (fits i))]
    exact h
  obtain ⟨m,hm⟩ := WhirPriorScalars.stable profile key _ u v after
  refine ⟨m,fun f hf => ?_⟩
  simp only [selected,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,
    WhirHonestAdaptiveScalar.result pick q _ u le (fresh tag label key front),hm f hf]

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldReader
