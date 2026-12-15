module
public import FormalProof4FHE.HasteBoots.WhirHonestRetryPosition

@[expose] public section
/-! Replay the earlier tuple scalar from the prefix of an observed
reciprocal request. This inspection never reads the target stream. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetryInspect
open InputIndexedOracle NativeTranscript ObservationReplay
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGamma (completed)
open WhirRowSearch (streamKey)
open WhirSharedMachine (shared)
open WhirRowReplay (stride key_length collect collect_done scalarOf)
open WhirLookupRetry (label)
open WhirHonestRetryPosition (distance)
noncomputable section

variable (pr : Digest) (i : ℕ)

def earlier (xs : Input) := xs.take (xs.length - distance pr i)

def inspect (f : ℕ) (xs : Input) (w : World) : Execution K := do
  if xs.length < distance pr i then return 0
  let st ← collect pr (label true) f (earlier pr i xs) w
  return scalarOf st

theorem certified (f : ℕ) (xs : Input) : Replayable (inspect pr i f xs) := by
  unfold inspect
  split
  · exact pure_replay _
  · exact bind_replay (OracleProgram.run_replay _) (by intro; exact pure_replay _)

theorem safe (f : ℕ) (xs : Input) (w : World) :
    CausalStreamExposure.seen (inspect pr i f xs w).run.2 (streamKey pr (label false) xs) = false := by
  unfold inspect
  split
  · rfl
  next h =>
    simp only [ObservationReplay.run_bind,collect,NativeFieldVector.run_collect,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    apply NativeFieldObservationScope.other_unseen
    change streamKey pr (label true) (earlier pr i xs) ≠ streamKey pr (label false) xs
    apply ne_of_apply_ne List.length
    rw [key_length,key_length pr (label false) xs,earlier,List.length_take]
    unfold distance stride at h ⊢
    omega

theorem recovered {a b xs : Input} {y : K} {w : World} {log : List Observation}
    (done : completed pr (label true) a b y (shared w) log)
    (sub : a <+: xs) (sz : xs.length = a.length + distance pr i) :
    ∃ n, ∀ f ≥ n, (inspect pr i f xs w).run.1 = y := by
  obtain ⟨n,st,draw,rfl,_⟩ := done
  have old : earlier pr i xs = a := by
    rw [earlier,sz,Nat.add_sub_cancel]
    exact (List.prefix_iff_eq_take.mp sub).symm
  refine ⟨n,fun f hf => ?_⟩
  have le : ¬ xs.length < distance pr i := by omega
  simp only [inspect,ite_eq_right le,old,ObservationReplay.run_bind,
    CanonicalTranscriptSampler.run_pure,collect_done pr (label true) f hf draw]

end
end FormalProof4FHE.HasteBoots.WhirHonestRetryInspect
