module
public import FormalProof4FHE.HasteBoots.WhirGkrMemory

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveMemory
open WhirGoldFour (K)
open WhirDeltaParent (Parent Observed child lookup cached child_header quoted decoded key read)
open WhirCacheAgreement (Commitments All Protected oldAt)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache protectedSet protected_card)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data Mask table packet base_same)
open WhirPriorScalars (Request View rate)
open WhirEtaBase (Extraction)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open ObservationReplay
open WhirPriorScalars (scan scan_safe scan_replay)
open WhirRowSearch (streamKey)
open scoped Classical
noncomputable section

open WhirSeedOrder (Ordered)
open WhirStoppedCache (frozenCache)
open WhirDeltaTransfer (roots)
open WhirGkrTrials (Test Listed)
open WhirCandidateLedger (Slot)
open WhirLedgerCandidates (memory)

open WhirOtp (Memory)
open WhirGamma (completed)

variable {S R V : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) {g : ℕ} (cfg : Config 15 2 13 106 g)

/-- The extraction may depend on the entire transcript. Only its auxiliary
root must already be present in the child prefix. -/
def Available (u : World) (pre : Input) (a : Memory) :=
  ∃ (p : Parent) (c : Commitments) (late : Cache) (data : Data) (beta : K) (mask : Mask)
    (e : Extraction ((packet c late data beta mask).frame cfg)),
    p.early.length = index ∧ Observed pr p u step start q ∧ (child pr p u).input <+: pre ∧
    c.ctx = ctx ∧ c.roots 0 = p.aux ∧ All c late (cache step start q u) ∧ e.base 0 = a

theorem extend {u : World} {pre post : Input} {a : Memory}
    (h : Available step start q pr ctx index cfg u pre a) (sub : pre <+: post) :
    Available step start q pr ctx index cfg u post a := by
  obtain ⟨p,c,l,d,b,m,e,len,obs,pref,rest⟩ := h
  exact ⟨p,c,l,d,b,m,e,len,obs,pref.trans sub,rest⟩

def cost (E : ℕ) := WhirForkCache.budget q + rate q (2^36 * E)

theorem protect (tag : Input) (inspect : ℕ → Input → World → Execution V)
    (certified : ∀ f pre, Replayable (inspect f pre))
    (safe : ∀ f pre u, CausalStreamExposure.seen (inspect f pre u).run.2 (streamKey pr tag pre) = false)
    (test : Input → V → Memory → K → Prop) (E : ℕ)
    (small : ∀ pre v a, (univ.filter (test pre v a)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ cost q E ∧
      ∀ u ∉ exc, ∀ pre post z, completed pr tag pre post z (shared u) (history step q start u).2 →
        ∀ v, (∃ n, ∀ f ≥ n, (inspect f pre u).run.1 = v) →
        ∀ a, Available step start q pr ctx index cfg u pre a → ¬ test pre v a z := by
  let readBoth (f : ℕ) (pre : Input) (w : World) : Execution (Cache × V) := do
    let old ← WhirStoppedCache.inspect step start q (streamKey pr tag pre) w
    let v ← inspect f pre w
    return (old,v)
  let candidate (pre : Input) (old : Cache) (i : Slot) :=
    memory (table cfg (roots ctx (lookup pr index old pre)) old ⟨0,0⟩) 0 i
  let tests (pre : Input) (v : Cache × V) (i : Slot) : Test E :=
    ⟨test pre v.2 (candidate pre v.1 i),small _ _ _⟩
  have replay : ∀ f pre, Replayable (readBoth f pre) := by
    intro f pre
    exact bind_replay (WhirStoppedCache.inspect_replay step start q _)
      (fun _ => bind_replay (certified f pre) (fun _ => pure_replay _))
  have fresh : ∀ f pre u, CausalStreamExposure.seen (readBoth f pre u).run.2
      (streamKey pr tag pre) = false := by
    intro f pre u
    simp only [readBoth,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],WhirStoppedCache.safe,safe,Bool.false_or]
  obtain ⟨ex1,s1,ok1⟩ := WhirGkrMemory.protect step start q pr tag ctx index
  obtain ⟨ex2,s2,ok2⟩ := WhirGamma.trials step start pr q tag readBoth replay fresh
    (fun pre v => WhirGkrTrials.anyBad (tests pre v)) (2^36 * E)
    (fun pre v => WhirGkrTrials.count (tests pre v))
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out pre post z done v stable a ha hit
  obtain ⟨p,c,late,data,beta,mask,e,len,obs,pref,domain,root,held,rfl⟩ := ha
  obtain ⟨found,early⟩ := ok1 u (fun h => out (.inl h)) p len obs pre post z pref done
  let old := oldAt step start q pr tag pre u
  let tab := table cfg (roots ctx p) old ⟨0,0⟩
  have same := WhirDeltaTransfer.same ctx cfg domain 0 (p := p) root early held data beta mask
  obtain ⟨i,mem⟩ := WhirDeltaGroups.covers (t := tab) 0 e rfl same
  apply ok2 u (fun h => out (.inr h)) pre z (WhirGamma.completed_observed step start pr q done) (old,v)
  · obtain ⟨n,hn⟩ := stable
    refine ⟨n,fun f hf => ?_⟩
    simp only [readBoth,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,hn f hf]
    rfl
  refine ⟨i,?_⟩
  change lookup pr index old pre = p at found
  simp only [tests,candidate,found]
  change test pre v (memory tab 0 i) z
  rwa [mem]

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveMemory
