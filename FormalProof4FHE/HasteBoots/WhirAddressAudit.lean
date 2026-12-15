module
public import FormalProof4FHE.HasteBoots.WhirAddressIdentity

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAddressAudit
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

/-- The same extraction witnesses all circuit checks and both stage implications. -/
def Report (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let packets := packets reg
  let left := source (first reg) (fun par => lg par.aux)
  let right := source (second reg) (fun par => rg par.aux)
  let stages := stages l z packets
  let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
  let pub := publicData ctx (registered (design (jobs stages)))
  let cfg := setup pow18 pr q stages ctx
  let old := oldAt machineStep prog q pr etaTag o.preEta w
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let c := circuit (registered (design (jobs stages)) a)
  let aux := WhirFinalPath.Setup.build q cfg
  let P := pack i old d o.beta
  Seen pr fuel w (history machineStep q prog w).2 (jobs stages a) ∧
  Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).left ∧
  Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).right ∧
  (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
  ∃ e : Extraction (P.frame aux.first.toConfig),
    (cross e P.weights P.sent).actual = P.sent ∧
    ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
    (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
    Correct c (e.base 0) (e.base 3) ∧
    Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
    Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
    Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
    Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
    Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
    Sound (stages a) (e.base 0) ∧
    Result left pr machineStep prog q index w i.commitments _ _
      (stages a).left (e.base 0) (e.base 1) ∧
    Result right pr machineStep prog q index w i.commitments _ _
      (stages a).right (e.base 0) (e.base 2) ∧
    (Execution machineStep prog w lc fuel pr (bits pow18) x _ (packets a).left.payload
      (addresses (lg (i.commitments.roots 0))) →
      Proven (packets a).left pr machineStep prog q index w i.commitments (e.base 0) (e.base 1)) ∧
    (Execution machineStep prog w rc fuel pr (bits pow18) y _ (packets a).right.payload
      (addresses (rg (i.commitments.roots 0))) →
      Proven (packets a).right pr machineStep prog q index w i.commitments (e.base 0) (e.base 2))

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (a,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg x y lc rc prog u a p o ∧
      WhirStageAudit.Pair l z pr fuel (packets reg) a u (history (step k) q prog u).2

theorem combine {bound : ENNReal}
    (ok : WhirAdaptiveAudit.Guarantee l z pow18 pr q fuel attempts mode reg ctx
      (fun par => lg par.aux) (fun par => rg par.aux) x y lc rc bound) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc bound := by
  obtain ⟨exc,sz,good⟩ := ok
  refine ⟨exc,sz,?_⟩
  intro w out a p o hit
  obtain ⟨rep,pair⟩ := good w out a p o hit
  obtain ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,hl,hr⟩ := rep
  exact ⟨⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,
    prove lg lc (bits pow18) x hl,prove rg rc (bits pow18) y hr⟩,pair⟩

theorem localBound
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : WhirAdaptiveAudit.Budget l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts
        (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg))
        (WhirLiftTerminal.jobs (stages l z (packets reg)))) reg ctx x y lc rc) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts
        (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg))
        (WhirLiftTerminal.jobs (stages l z (packets reg)))) reg ctx lg rg x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ reg ctx lg rg x y lc rc
    (WhirAdaptiveAudit.localBound l z pow18 pr q fuel attempts mode reg ctx
      (fun par => lg par.aux) (fun par => rg par.aux) x y lc rc hq hn hl hr fl fr budget)

theorem original
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z (packets reg))))
    (anchors : WhirMuGate.Certificate l z pr fuel attempts mode (packets reg))
    (draws : Certificate l z pr fuel attempts mode (packets reg))
    (budget : WhirAdaptiveAudit.Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
    (WhirAdaptiveAudit.original l z pow18 pr q fuel attempts mode reg ctx
      (fun par => lg par.aux) (fun par => rg par.aux) x y lc rc hq hn hl hr fl fr prior anchors draws budget)

theorem unchanged
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : WhirAdaptiveAudit.Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z (packets reg)))
          (publicData ctx (registered (design (jobs (stages l z (packets reg))))))
          (tail pow18 pr q fuel (stages l z (packets reg)) ctx)) +
        law (missed l z pr fuel attempts mode (packets reg) pow18 q ctx) +
        law (WhirAdaptiveAudit.Missing l z pow18 pr q fuel attempts mode reg ctx)) :=
  combine l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
    (WhirAdaptiveAudit.unchanged l z pow18 pr q fuel attempts mode reg ctx
      (fun par => lg par.aux) (fun par => rg par.aux) x y lc rc hq hn hl hr fl fr budget)

end
end FormalProof4FHE.HasteBoots.WhirAddressAudit
