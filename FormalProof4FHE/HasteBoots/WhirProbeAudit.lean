module
public import FormalProof4FHE.HasteBoots.WhirAddressAudit
public import FormalProof4FHE.HasteBoots.WhirProbeNumeric
public import FormalProof4FHE.HasteBoots.WhirProbePrice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeAudit
open WhirProbeNumeric (queries unique rounds)
open WhirProbePrice (extra)
open WhirAddressAudit (Guarantee)
open WhirAdaptiveAudit (penalty Budget)
open WhirPriorScalars (rate)
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Machine bits)
open WhirRootRegistration (Registry source first second packets)
open WhirAddressIdentity (Proven prove)
open WhirRowAddress (addresses Execution)
open WhirUniqueScalar (risk)
open WhirGkrExecution (muTag)
open WhirLiftCache (Groups)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLiftFreeze (Source Result)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirMultiplicity (publicData circuit)
open WhirForkVerifier (Wire Output stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

open WhirCausalVerifier (setup program)
open WhirJointBatch (main)
open WhirStageAudit (audit Certificate missed)
open WhirMachineTransfer (loss)
open WhirCausalVerifier (tail)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (reg : Registry l z br ks n m k) (ctx : Digest)
    (lg : Digest → Groups gl rl) (rg : Digest → Groups gr rr)

variable (x y : Machine k q) (lc rc : Digest)

theorem numeric (hq : q ≤ 2^46) : extra q + penalty q ≤ 1 / 2^81 := by
  have bound : WhirProbeBack.cost q ≤ (7 / 2^85 + 1 / 2^110) + (1 / 2^110 + 1 / 2^110) :=
    add_le_add (queries q hq) (add_le_add (unique q hq) (rounds q hq))
  have small : penalty q ≤ penalty (2^46) := by unfold penalty risk; gcongr
  let rest := fun n => (WhirVeilOffsets.cost n + WhirVeilOffsets.cost n) +
    (WhirAuthenticatedChain.cost n + (WhirSeedPrefix.risk n 32 + WhirSeedPrefix.risk n 32))
  have h : rest q ≤ rest (2^46) := by
    unfold rest WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
    gcongr
  refine (add_le_add (add_le_add (add_le_add bound bound) h) small).trans ?_
  unfold rest penalty risk WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem budget (hq : q ≤ 2^46) :
    Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc := by
  let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
  have h := WhirProbePrice.price l z pow18 pr q fuel (packets reg) x y lc rc prog
  rw [WhirFalseOpening.exactBad] at h
  exact (add_le_add h le_rfl).trans (numeric q hq)

theorem localBound
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts
        (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg))
        (WhirLiftTerminal.jobs (stages l z (packets reg)))) reg ctx lg rg x y lc rc (1 / 2^80) :=
  WhirAddressAudit.localBound l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
    hq hn hl hr fl fr (budget l z pow18 pr q fuel attempts _ reg ctx x y lc rc hq)

theorem original
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z (packets reg))))
    (anchors : WhirMuGate.Certificate l z pr fuel attempts mode (packets reg))
    (draws : Certificate l z pr fuel attempts mode (packets reg)) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc (1 / 2^80) :=
  WhirAddressAudit.original l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
    hq hn hl hr fl fr prior anchors draws (budget l z pow18 pr q fuel attempts _ reg ctx x y lc rc hq)

theorem unchanged
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z (packets reg)))
          (publicData ctx (registered (design (jobs (stages l z (packets reg))))))
          (tail pow18 pr q fuel (stages l z (packets reg)) ctx)) +
        law (missed l z pr fuel attempts mode (packets reg) pow18 q ctx) +
        law (WhirAdaptiveAudit.Missing l z pow18 pr q fuel attempts mode reg ctx)) :=
  WhirAddressAudit.unchanged l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
    hq hn hl hr fl fr (budget l z pow18 pr q fuel attempts _ reg ctx x y lc rc hq)

end
end FormalProof4FHE.HasteBoots.WhirProbeAudit
