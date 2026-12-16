module
public import FormalProof4FHE.HasteBoots.WhirHonestMainChecks

@[expose] public section
/-! Charge the reader-independent events once on the selected program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMainPrice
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


open WhirHonestMainChecks (Checks protect fixed remaining)
open WhirVeilOffsets (tailEnd)

def paid (q : ℕ) := (fixed q + fixed q) +
    (WhirAuthenticatedChain.cost q + (WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q 32))

theorem split (q : ℕ) :
    paid q + (remaining q + remaining q) = WhirProbePrice.extra q := by
  unfold paid fixed remaining WhirProbePrice.extra WhirProbeBack.cost
  ac_rfl

theorem price :
    ∃ e : Set World, law e ≤ paid q ∧
      ∀ w ∉ e, ∀ {pl' pk' rl' rr' : ℕ} (a : Spec pl' rl') (b : Spec pk' rr'),
      tailEnd pr a = tailEnd pr l → tailEnd pr b = tailEnd pr z →
      Checks (step k) prog q lc pr (bits pow18) x a w →
      Checks (step k) prog q rc pr (bits pow18) y b w →
      ∀ {br ks : Setup} {n m : ℕ} (pkg : Parent → Package a b br ks n m k) (fuel : ℕ),
      w ∉ bad a b pow18 pr q fuel pkg x y lc rc prog := by
  obtain ⟨el,sl,hl⟩ := protect (step k) prog q lc pr (bits pow18) x l
  obtain ⟨er,sr,hr⟩ := protect (step k) prog q rc pr (bits pow18) y z
  have safe : law {u | Collision (cache (step k) prog q u)} ≤ WhirAuthenticatedChain.cost q := by
    refine (measure_mono ?_).trans (WhirMerkleCache.bound (step k) prog q
      (fun _ _ => ∅) q (2^16) le_rfl (by intro u; simp [WhirMerkleCache.chosen]))
    exact fun _ h => Or.inl h
  have timing := WhirSeedPrefix.bound (step k) prog q 32 le_rfl
  let lost := {u | Collision (cache (step k) prog q u)}
  let allBad := WhirTotalView.bad ∪ ((el ∪ er) ∪ (lost ∪ WhirSeedPrefix.bad (step k) prog q 32))
  refine ⟨allBad,(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add sl sr))
      ((measure_union_le _ _).trans (add_le_add safe timing)))
  intro w outside pl' pk' rl' rr' a b eqL eqR checkL checkR br ks n m pkg fuel
  rintro ⟨parent,p,o,_,draws,fail⟩
  simp only [allBad,lost,Set.mem_union,Set.mem_ofPred_eq,not_or] at outside
  obtain ⟨good,⟨ol,orr⟩,clean,timely⟩ := outside
  obtain ⟨leftSound,one⟩ := hl w ol a eqL
  obtain ⟨rightSound,two⟩ := hr w orr b eqR
  rcases fail with ⟨run,no⟩ | ⟨run,no⟩
  · exact no (one checkL _ (chain (step k) prog w lc fuel pr (bits pow18) x a (full (cache (step k) prog q w))
      (pkg parent).leftWidth _ draws.1 good timely clean leftSound
      (complete _ _ _ _ _ _ _ _ _ _ run)))
  · exact no (two checkR _ (chain (step k) prog w rc fuel pr (bits pow18) y b (full (cache (step k) prog q w))
      (pkg parent).rightWidth _ draws.2 good timely clean rightSound
      (complete _ _ _ _ _ _ _ _ _ _ run)))

end
end FormalProof4FHE.HasteBoots.WhirHonestMainPrice
