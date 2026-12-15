module
public import FormalProof4FHE.HasteBoots.WhirExactReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirReaderBudget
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
open WhirChosenAudit (branch selected penalty)
open WhirObservedAudit (extra)
open WhirExactReader (tested)
open WhirPriorScalars (rate)
open WhirReaderChoice (Plan choose risk)
open WhirMainStages (charge)
variable (lc rc : Digest)

def allowance : ENNReal := 63 / 2^90

theorem numeric (hq : q ≤ 2^46) :
    (1 / 2^81 : ENNReal) + extra q + allowance ≤ 1 / 2^80 := by
  have cap : extra q ≤ extra (2^46) := by
    unfold extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
    gcongr
  refine (add_le_add (add_le_add le_rfl cap) le_rfl).trans ?_
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk allowance
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  let maps := selected l z pow18 pr q fuel attempts mode packets ctx x y lc rc
  let a := readers (step k) lc pr (bits pow18) x l maps.1
  let b := readers (step k) rc pr (bits pow18) y z maps.2
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ parent p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (parent,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts packets ctx left right a b prog u parent p o ∧
      WhirStageAudit.Pair l z pr fuel packets parent u (history (step k) q prog u).2 ∧
      branch pow18 pr q fuel _ (packets parent).left.payload x a lc prog u ∧
      branch pow18 pr q fuel _ (packets parent).right.payload y b rc prog u

def Budget (bound total : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  ∃ maps, bound + extra q + tested l z pow18 pr q fuel packets x y lc rc prog maps ≤ total

theorem enough (hq : q ≤ 2^46)
    (small : let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
             ∃ maps, tested l z pow18 pr q fuel packets x y lc rc prog maps ≤ allowance) :
    Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc (1 / 2^81) (1 / 2^80) := by
  obtain ⟨maps,h⟩ := small
  exact ⟨maps,(add_le_add le_rfl h).trans (numeric q hq)⟩

theorem combine {bound total : ENNReal}
    (budget : Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc bound total)
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode packets pow18 q ctx left right bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  obtain ⟨maps,h⟩ := budget
  have cap : penalty l z pow18 pr q fuel attempts mode packets ctx x y lc rc ≤
      tested l z pow18 pr q fuel packets x y lc rc prog maps :=
    (WhirExactReader.threshold l z pow18 pr q fuel packets x y lc rc prog _).mpr ⟨maps,le_rfl⟩
  obtain ⟨exc,small,report⟩ := WhirChosenAudit.combine l z pow18 pr q fuel attempts mode
    packets ctx left right x y lc rc (bound := bound + extra q)
    (WhirObservedAudit.combine l z pow18 pr q fuel attempts mode packets ctx left right
      x y lc rc _ _ le_rfl ok)
  exact ⟨exc,small.trans ((add_le_add le_rfl cap).trans h),report⟩

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : Budget l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx x y lc rc (1 / 2^81) (1 / 2^80)) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y lc rc budget
    (WhirStageAudit.localBound l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets)
    (budget : Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc (1 / 2^81) (1 / 2^80)) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc budget
    (WhirStageAudit.original l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc (1 / 2^81) (1 / 2^80)) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc (by
    obtain ⟨maps,cap⟩ := budget
    refine ⟨maps,?_⟩
    rw [add_right_comm _ _ (extra q),add_right_comm (1 / 2^81 : ENNReal),
      add_right_comm _ _ (WhirExactReader.tested _ _ _ _ _ _ _ _ _ _ _ _ _),
      add_right_comm (1 / 2^81 + extra q : ENNReal)]
    exact add_le_add (add_le_add cap le_rfl) le_rfl)
    (WhirStageAudit.unchanged l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirReaderBudget
