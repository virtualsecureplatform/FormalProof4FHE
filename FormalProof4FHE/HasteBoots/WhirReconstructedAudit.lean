module
public import FormalProof4FHE.HasteBoots.WhirMainReconstruct

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirReconstructedAudit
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

open WhirAuthenticatedChain (Slot)
variable (x y : Machine k q)
    (slots : Fin 6 → Slot (WhirForkExecution.Check (WhirForkVerifier.Result k))
      (Option (WhirForkVerifier.Result k)))

open WhirMainReconstruct (Caches readers Execution chain)
open WhirMainInner (schedule node)
open WhirMainStages (opening)
variable (lc rc : Digest) (lm rm : Caches)

def branch {p r : ℕ} (spec : Spec p r) (msg : WhirStageReader.Message spec)
    (seed selected : Machine k q) (context : Digest) (maps : Caches)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World) :=
  Execution (step k) prog w slots context fuel pr (bits pow18) seed spec msg maps →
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
      branch pow18 pr q fuel slots _ (packets parent).left.payload x a lc lm prog u ∧
      branch pow18 pr q fuel slots _ (packets parent).right.payload y b rc rm prog u

theorem combine {bound : ENNReal}
    (ok : WhirVeilAudit.Guarantee l z pow18 pr q fuel attempts mode packets ctx left right
      (readers (step k) lc pr (bits pow18) x l lm)
      (readers (step k) rc pr (bits pow18) y z rm) slots bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y slots lc rc lm rm bound := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  obtain ⟨exc,cost,applyOk⟩ := ok
  refine ⟨exc,cost,?_⟩
  intro u outside parent p o hit
  obtain ⟨clean,good,timely,sl,sr,accepted⟩ := applyOk u outside
  obtain ⟨report,draws,_⟩ := accepted parent p o hit
  refine ⟨report,draws,?_,?_⟩
  · exact chain (step k) prog u slots lc fuel pr (bits pow18) x l lm
      (packets parent).leftWidth _ draws.1 good timely clean.1 clean.2 sl
  · exact chain (step k) prog u slots rc fuel pr (bits pow18) y z rm
      (packets parent).rightWidth _ draws.2 good timely clean.1 clean.2 sr

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y slots lc rc lm rm (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y slots lc rc lm rm
    (WhirVeilAudit.localBound l z pow18 pr q fuel attempts mode packets ctx left right
      _ _ slots dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y slots lc rc lm rm (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y slots lc rc lm rm
    (WhirVeilAudit.original l z pow18 pr q fuel attempts mode packets ctx left right
      _ _ slots dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y slots lc rc lm rm
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y slots lc rc lm rm
    (WhirVeilAudit.unchanged l z pow18 pr q fuel attempts mode packets ctx left right
      _ _ slots dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirReconstructedAudit
