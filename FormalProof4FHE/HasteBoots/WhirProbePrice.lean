module
public import FormalProof4FHE.HasteBoots.WhirProbeBack
public import FormalProof4FHE.HasteBoots.WhirFalseOpening

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbePrice
open WhirFalseOpening (bad)
open WhirProbeObserved (chain)
open WhirMainRaw (full complete)
noncomputable section
open WhirStageReader (Spec Package stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory InputIndexedOracle NativeTranscript
open WhirLookupRegistration (Setup Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirRepresentative (step)
open WhirReaderChoice (Plan)
open WhirPreludeCases (tape)
open WhirPacketMass (logs weight mass)
open WhirMerkleCache (past stable)
open WhirChosenAudit (fails)
open WhirLogReplay (raw execution passed)
open WhirMainInner (Inner)
open WhirMainStages (opening)
open WhirStageAudit (Pair)
open WhirMainReconstruct (readers)
open WhirMultiProof (Collision)
open WhirMerkleCache (cache)

variable {br ks : Setup} {n m k rl rr pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (packets : Parent → Package l z br ks n m k)
    (x y : Machine k q) (lc rc : Digest)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))


def extra (q : ℕ) := (WhirProbeBack.cost q + WhirProbeBack.cost q) +
  ((WhirVeilOffsets.cost q + WhirVeilOffsets.cost q) +
    (WhirAuthenticatedChain.cost q + (WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q 32)))

theorem price :
    law (bad l z pow18 pr q fuel packets x y lc rc prog) ≤ extra q := by
  obtain ⟨el,sl,hl⟩ := WhirProbeBack.sound (step k) prog q lc pr (bits pow18) x l
  obtain ⟨er,sr,hr⟩ := WhirProbeBack.sound (step k) prog q rc pr (bits pow18) y z
  let e := el ∪ er
  have se := (measure_union_le el er (μ := law)).trans (add_le_add sl sr)
  obtain ⟨f,sf,hf⟩ := WhirVeilOffsets.sound pr l (step k) prog q
  obtain ⟨j,sj,hj⟩ := WhirVeilOffsets.sound pr z (step k) prog q
  have safe : law {u | Collision (cache (step k) prog q u)} ≤ WhirAuthenticatedChain.cost q := by
    refine (measure_mono ?_).trans (WhirMerkleCache.bound (step k) prog q
      (fun _ _ => ∅) q (2^16) le_rfl (by intro u; simp [WhirMerkleCache.chosen]))
    exact fun _ h => Or.inl h
  have timing := WhirSeedPrefix.bound (step k) prog q 32 le_rfl
  let lost := {u | Collision (cache (step k) prog q u)}
  let allBad := WhirTotalView.bad ∪ (e ∪ ((f ∪ j) ∪ (lost ∪ WhirSeedPrefix.bad (step k) prog q 32)))
  refine (measure_mono (t := allBad) ?_).trans ?_
  swap
  · refine (measure_union_le _ _).trans ?_
    rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans
      ((add_le_add se ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add sf sj))
        ((measure_union_le _ _).trans (add_le_add safe timing))))).trans le_rfl)
  rintro w ⟨parent,p,o,hit,draws,fail⟩
  by_contra outside
  unfold allBad at outside
  rw [Set.mem_union,not_or] at outside
  obtain ⟨good,out⟩ := outside
  simp only [e,lost,Set.mem_union,Set.mem_ofPred_eq,not_or] at out
  have leftSound := hf w out.2.1.1
  have rightSound := hj w out.2.1.2
  have timely := out.2.2.2
  have clean := out.2.2.1
  rcases fail with ⟨run,no⟩ | ⟨run,no⟩
  · exact no (hl w out.1.1 _ (chain (step k) prog w lc fuel pr (bits pow18) x l (full (cache (step k) prog q w))
      (packets parent).leftWidth _ draws.1 good timely clean leftSound
      (complete _ _ _ _ _ _ _ _ _ _ run)))
  · exact no (hr w out.1.2 _ (chain (step k) prog w rc fuel pr (bits pow18) y z (full (cache (step k) prog q w))
      (packets parent).rightWidth _ draws.2 good timely clean rightSound
      (complete _ _ _ _ _ _ _ _ _ _ run)))

end
end FormalProof4FHE.HasteBoots.WhirProbePrice
