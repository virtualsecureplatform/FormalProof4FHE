module
public import FormalProof4FHE.HasteBoots.WhirMerkleCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStoppedCache
open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine WhirMultiProof
open WhirMerkleCache WhirGoldFour WhirGamma WhirRowSearch
open NativeRootMessage (Digest)
open ObservationReplay MeasureTheory Finset
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → Command S R) (start : S) (q : ℕ)

def before (key : Input) := cut step start (fun _ h => first step h = some key) q
def frozenCache (key : Input) (u : World) :=
  cache step start (before step start q key u) u

def inspect (key : Input) (u : World) : Execution Cache :=
  WriterT.mk (frozenCache step start q key u,
    (past step start (before step start q key u) u).run.2)

theorem inspect_replay (key : Input) : Replayable (inspect step start q key) := by
  constructor
  · intro u
    exact (replay step start _).truthful u
  · intro u v h
    let i := before step start q key u
    have eq := (replay step start i).replay u v h
    have he : before step start q key v = i :=
      cut_stable step start _ q i u v eq le_rfl
    simp only [inspect,WriterT.run_mk,frozenCache,he]
    rw [(stable step start (le_refl i) u v eq).2,eq]

theorem unseen (key : Input) (u : World) :
    seen step key (before step start q key u) start u = false := by
  by_contra! h
  obtain ⟨i,_,_,hi⟩ := onset step start _ u key (Bool.eq_true_of_not_eq_false h)
  apply i.isLt.not_ge
  have least (stop : ℕ → ((S ⊕ R) × List Observation) → Prop)
      (hit : stop i (history step i start u)) : cut step start stop q u ≤ i.val :=
    Nat.find_min' (exists_cut step start stop q u) (.inr hit)
  exact least (fun _ h => first step h = some key) hi

theorem safe (key : Input) (u : World) :
    CausalStreamExposure.seen (inspect step start q key u).run.2 key = false := by
  let i := before step start q key u
  have h := unseen step start q key u
  change CausalStreamExposure.seen ((history step i start u).2.map view ++
    (keys (history step i start u).2).map (reveal u)) key = false
  rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],exposure]
  change (seen step key i start u || _) = false
  rw [show seen step key i start u = false from h,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨o,ho,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ho
  simp [CausalStreamExposure.touches,reveal,bytes] at yes
  subst x
  exact Bool.eq_false_iff.mp h ((mem_keys _ _).mp hx)

open WhirPriorScalars (Request View Ready scan scan_replay scan_safe rate)
variable {r : ℕ} (profile : Digest) (tag : Input) (plan : Fin r → Request)

def readPast (f : ℕ) (pre : Input) (u : World) : Execution (Cache × View r) := do
  let c ← inspect step start q (streamKey profile tag pre) u
  let v ← scan profile f pre plan u
  return (c,v)

theorem charge (bad : Input → Cache → View r → K → Prop)
    (E : ℕ) (small : ∀ pre c v, (univ.filter (bad pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
      ∀ u ∉ exc, ∀ pre post z, completed profile tag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v →
          ¬ bad pre (frozenCache step start q (streamKey profile tag pre) u) v z := by
  have rp (f pre) : Replayable (readPast step start q profile tag plan f pre) := by
    apply bind_replay (inspect_replay step start q _)
    intro c
    exact bind_replay (scan_replay profile f pre plan) (fun _ => pure_replay _)
  have free (f pre u) : CausalStreamExposure.seen
      (readPast step start q profile tag plan f pre u).run.2 (streamKey profile tag pre) = false := by
    simp only [readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],safe,scan_safe,Bool.false_or]
  obtain ⟨e,b,h⟩ := trials step start profile q tag _ rp free (fun pre v => bad pre v.1 v.2)
    E (fun pre v => small pre v.1 v.2)
  refine ⟨e,b,?_⟩
  intro u out pre post z done v ready
  apply h u out pre z (completed_observed step start profile q done)
    (frozenCache step start q (streamKey profile tag pre) u,v)
  obtain ⟨N,hN⟩ := WhirPriorScalars.stable profile pre plan u v ready
  refine ⟨N,fun f hf => ?_⟩
  simp only [readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,hN f hf]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirStoppedCache
