module
public import FormalProof4FHE.HasteBoots.WhirFalseOpening

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRawAudit
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Machine bits opening)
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

open WhirFalseOpening (bad observed residual count exactBad exactResidual)
open WhirReaderChoice (Plan)
open WhirMainInner (Inner)
open WhirObservedAudit (extra)
variable (lc rc : Digest)

def valid {p r : ℕ} (spec : Spec p r) (msg : WhirStageReader.Message spec)
    (seed : Machine k q) (c : Digest)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World) :=
  WhirMainRaw.Execution (step k) prog w c fuel pr (bits pow18) seed spec msg →
    Inner (opening spec msg pr)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ parent p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (parent,p,o)) →
      WhirStageReader.Report (index := index) l z pow18 pr q fuel attempts packets ctx
        left right prog u parent p o ∧
      WhirStageAudit.Pair l z pr fuel packets parent u (history (step k) q prog u).2 ∧
      valid pow18 pr q fuel _ (packets parent).left.payload x lc prog u ∧
      valid pow18 pr q fuel _ (packets parent).right.payload y rc prog u

def cost :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  count q prog (bad l z pow18 pr q fuel packets x y lc rc prog)

theorem combine {bound total : ENNReal}
    (cap : bound + cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤ total)
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode packets pow18 q ctx left right bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  obtain ⟨e,se,he⟩ := ok
  refine ⟨e ∪ bad l z pow18 pr q fuel packets x y lc rc prog,
    (measure_union_le _ _).trans ((add_le_add se (le_of_eq
      (exactBad l z pow18 pr q fuel packets x y lc rc prog))).trans cap),?_⟩
  intro w out parent p o hit
  rw [Set.mem_union,not_or] at out
  obtain ⟨rep,pair⟩ := he w out.1 parent p o hit
  refine ⟨rep,pair,?_,?_⟩
  · intro run
    exact Classical.byContradiction fun no => out.2 ⟨parent,p,o,hit,pair,Or.inl ⟨run,no⟩⟩
  · intro run
    exact Classical.byContradiction fun no => out.2 ⟨parent,p,o,hit,pair,Or.inr ⟨run,no⟩⟩

theorem relative (hq : q ≤ 2^46) (maps : Plan)
    (cover : let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
             8 * cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤
               9 * count q prog (observed l z pow18 pr q fuel packets x y lc rc prog maps)) :
    cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤ 1 / 2^81 := by
  unfold cost
  dsimp only
  rw [← exactBad]
  exact WhirFalseOpening.relative _ _ _ _ _ _ _ _ _ _ _ _ hq maps cover

theorem residualBound (maps : Plan) :
    let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
    cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤
      extra q + count q prog (residual l z pow18 pr q fuel packets x y lc rc prog maps) := by
  intro prog
  unfold cost
  dsimp only
  rw [← exactBad,← exactResidual]
  exact WhirFalseOpening.bound _ _ _ _ _ _ _ _ _ _ _ _ maps

theorem previous {base total : ENNReal}
    (budget : WhirReaderBudget.Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc base total) :
    base + cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤ total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  obtain ⟨maps,h⟩ := budget
  rw [WhirExactReader.tested_eq,add_assoc] at h
  unfold cost
  dsimp only
  rw [← exactBad]
  exact (add_le_add le_rfl ((WhirFalseOpening.bound l z pow18 pr q fuel packets x y lc rc prog maps).trans
    (add_le_add le_rfl (measure_mono (WhirFalseOpening.subset _ _ _ _ _ _ _ _ _ _ _ _ maps))))).trans h

theorem half : (1 / 2^81 : ENNReal) + 1 / 2^81 = 1 / 2^80 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : cost l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx x y lc rc ≤ 1 / 2^81) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y lc rc ((add_le_add le_rfl budget).trans half.le)
    (WhirStageAudit.localBound l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets)
    (budget : cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤ 1 / 2^81) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc ((add_le_add le_rfl budget).trans half.le)
    (WhirStageAudit.original l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : cost l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤ 1 / 2^81) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc (by
    rw [add_right_comm _ _ (cost _ _ _ _ _ _ _ _ _ _ _ _ _ _),
      add_right_comm (1 / 2^81 : ENNReal) _ (cost _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
    exact add_le_add (add_le_add ((add_le_add le_rfl budget).trans half.le) le_rfl) le_rfl)
    (WhirStageAudit.unchanged l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirRawAudit
