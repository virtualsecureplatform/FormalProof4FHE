module
public import FormalProof4FHE.HasteBoots.WhirMainObserved

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirObservedAudit
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Report Machine bits)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}
open WhirLiftTerminal (jobs)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirMultiplicity (publicData)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirJointBatch (main)
open WhirStageAudit (audit Certificate missed)
open WhirMachineTransfer (loss)
open WhirCausalVerifier (tail)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

variable (x y : Machine k q)

open WhirMainReconstruct (Caches readers)
open WhirMainObserved (Execution chain)
open WhirMainStages (charge)
open WhirMerkleCache (cache)
open WhirMultiProof (Collision)
open WhirMainInner (schedule node)
open WhirMainStages (opening)
variable (lc rc : Digest) (lm rm : Caches)

def branch {p r : ℕ} (spec : Spec p r) (msg : WhirStageReader.Message spec)
    (seed selected : Machine k q) (context : Digest) (maps : Caches)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World) :=
  Execution (step k) prog w context fuel pr (bits pow18) seed spec msg maps →
  WhirMainFold.Chain (step k) prog q (schedule pr (bits pow18) selected) w
    (node pr (bits pow18) selected (opening spec msg pr))

/-- The two implications share the same exceptional event, verifier log
and extraction as the report. Both use fixed cache functions. -/
def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  let a := readers (step k) lc pr (bits pow18) x l lm
  let b := readers (step k) rc pr (bits pow18) y z rm
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ parent p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (parent,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts packets ctx left right a b prog u parent p o ∧
      WhirStageAudit.Pair l z pr fuel packets parent u (history (step k) q prog u).2 ∧
      branch pow18 pr q fuel _ (packets parent).left.payload x a lc lm prog u ∧
      branch pow18 pr q fuel _ (packets parent).right.payload y b rc rm prog u

def extra (q : ℕ) := (charge q + charge q) + ((WhirVeilOffsets.cost q + WhirVeilOffsets.cost q) +
  (WhirAuthenticatedChain.cost q +
    (WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q 32)))

theorem numeric (hq : q ≤ 2^46) :
    (1 / 2^81 : ENNReal) + extra q ≤ 1 / 2^80 := by
  apply le_trans _ (WhirVeilAudit.numeric q hq)
  unfold extra WhirVeilAudit.extra
  have le : WhirAuthenticatedChain.cost q ≤ ((7 : ℕ) : ENNReal) * WhirAuthenticatedChain.cost q :=
    le_mul_of_one_le_left' (by norm_num)
  gcongr

theorem combine {bound total : ENNReal}
    (cap : bound + extra q ≤ total)
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode packets pow18 q ctx left right bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc lm rm total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  let a := readers (step k) lc pr (bits pow18) x l lm
  let b := readers (step k) rc pr (bits pow18) y z rm
  obtain ⟨e,se,he⟩ := WhirMainStages.combine l z pow18 pr q fuel attempts mode packets ctx
    left right a b le_rfl ok
  obtain ⟨f,sf,hf⟩ := WhirVeilOffsets.sound pr l (step k) prog q
  obtain ⟨j,sj,hj⟩ := WhirVeilOffsets.sound pr z (step k) prog q
  rw [extra,← add_assoc] at cap
  have safe : law {u | Collision (cache (step k) prog q u)} ≤ WhirAuthenticatedChain.cost q := by
    refine (measure_mono ?_).trans (WhirMerkleCache.bound (step k) prog q
      (fun _ _ => ∅) q (2^16) le_rfl (by intro u; simp [WhirMerkleCache.chosen]))
    exact fun _ h => Or.inl h
  have timing := WhirSeedPrefix.bound (step k) prog q 32 le_rfl
  let lost := {u | Collision (cache (step k) prog q u)}
  refine ⟨WhirTotalView.bad ∪ (e ∪ ((f ∪ j) ∪ (lost ∪ WhirSeedPrefix.bad (step k) prog q 32))),(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans
      ((add_le_add se ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add sf sj))
        ((measure_union_le _ _).trans (add_le_add safe timing))))).trans cap)
  intro w outside
  rw [Set.mem_union,not_or] at outside
  obtain ⟨good,out⟩ := outside
  simp only [lost,Set.mem_union,Set.mem_ofPred_eq,not_or] at out
  have leftSound := hf w out.2.1.1
  have rightSound := hj w out.2.1.2
  have timely := out.2.2.2
  have clean := out.2.2.1
  intro parent p o hit
  obtain ⟨report,draws⟩ := he w out.1 parent p o hit
  refine ⟨report,draws,?_,?_⟩
  · exact chain (step k) prog w lc fuel pr (bits pow18) x l lm
      (packets parent).leftWidth _ draws.1 good timely clean leftSound
  · exact chain (step k) prog w rc fuel pr (bits pow18) y z rm
      (packets parent).rightWidth _ draws.2 good timely clean rightSound

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y lc rc lm rm (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y lc rc lm rm (numeric q hq)
    (WhirStageAudit.localBound l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc lm rm (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc lm rm (numeric q hq)
    (WhirStageAudit.original l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc lm rm
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc lm rm (by
    rw [add_right_comm _ _ (extra q),add_right_comm (1 / 2^81 : ENNReal)]
    exact add_le_add (add_le_add (numeric q hq) le_rfl) le_rfl)
    (WhirStageAudit.unchanged l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirObservedAudit
