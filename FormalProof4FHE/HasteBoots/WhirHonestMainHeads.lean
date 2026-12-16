module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldWire
public import FormalProof4FHE.HasteBoots.WhirHonestMainBack
import all FormalProof4FHE.HasteBoots.WhirHonestFoldLink

@[expose] public section
/-! Recover the initial framing byte before using main opening soundness. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMainHeads
open WhirHonestFoldLink (Ready resize)
open InputIndexedOracle NativeTranscript ObservationReplay OracleProgram
open NativeRootMessage (Digest)
open WhirStageReader (Spec stages planAt)
open WhirSharedMachine (shared history)
open WhirLookupRegistration (Setup Prelude)
open WhirAuxFork (Parent)
open WhirCausalVerifier (tail setup RoundReport)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (step)
open WhirLiftTerminal (jobs)
open WhirStageLoss (runProgram)
open WhirAdaptiveAudit (Missing penalty)
open WhirRootRegistration (Registry packets source first second)
open scoped Classical
noncomputable section

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (pr : Digest) [NeZero k]
    (q fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)

open WhirMainStages (Machine bits)
open WhirLiftCache (Groups)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirGkrExecution (muTag)
open WhirAdaptiveLink (link)
open WhirAddressIdentity (prove)
open WhirAnchorLoss (allowance)
open MeasureTheory
variable {gl gr : ℕ} (lg : Digest → Groups gl rl) (rg : Digest → Groups gr rr)
    (x y : Machine k q) (lc rc : Digest)

open WhirHonestStagePairBound (Correct)
open WhirHonestFoldStage (Local)
open WhirHonestAdaptiveReport (config)
open WhirHonestFoldRecovery (recover)

variable (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (w : World) (a : Parent) (p : Wire k) (o : Output k)

theorem heads
    (rep : WhirCausalVerifier.Report (index := index) pow18 pr q fuel attempts
      (stages l z (packets reg)) ctx (source (first reg) (fun par => lg par.aux))
      (source (second reg) (fun par => rg par.aux)) prog w a p o)
    (safe : Ready (index := index) l z pow18 pr q reg ctx lg rg prog w)
    (unique : WhirUniqueScalar.Unique (step k) prog q pr muTag w)
    (held : WhirCacheAgreement.All (WhirForkCache.commits ctx a)
      (WhirCacheAgreement.oldAt (step k) prog q pr WhirSharedSumcheck.etaTag o.preEta w)
      (WhirMerkleCache.cache (step k) prog q w))
    (anchors : WhirMuGate.Pair l z pr fuel (packets reg) a w (history (step k) q prog w).2) :
    (packets reg a).left.payload.head.head? = some 0 ∧
    (packets reg a).right.payload.head.head? = some 0 := by
  let left := fun par : WhirDeltaParent.Parent => lg par.aux
  let right := fun par : WhirDeltaParent.Parent => rg par.aux
  obtain ⟨al,ar⟩ := anchors
  obtain ⟨ol,oright⟩ := safe
  obtain ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,st,resL,resR⟩ := rep
  constructor
  · have ready := ol
    rw [← resize (index := index) pr q ctx _ _ _ _ _ (packets reg a).leftWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).1
    obtain ⟨par,fst,last,loc,_⟩ := recover (packets reg a).left (source (first reg) left)
        i zero ready.2 ready.1 rfl held resL rfl entry
    have sub := WhirMuAnchor.extendsChild unique loc al
    apply WhirHonestAdaptiveSumcheck.extend _ sub
    obtain ⟨_,eq⟩ := WhirDeltaParent.child_header pr par w
    rw [eq]
    rfl
  · have ready := oright
    rw [← resize (index := index) pr q ctx _ _ _ _ _ (packets reg a).rightWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).2
    obtain ⟨par,fst,last,loc,_⟩ := recover (packets reg a).right (source (second reg) right)
        i zero ready.2 ready.1 rfl held resR rfl entry
    have sub := WhirMuAnchor.extendsChild unique loc ar
    apply WhirHonestAdaptiveSumcheck.extend _ sub
    obtain ⟨_,eq⟩ := WhirDeltaParent.child_header pr par w
    rw [eq]
    rfl

end
section
open WhirHonestFoldWire (Base Ready)
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirTableInput (groups payload)
open WhirRootRegistration (packets source first second)
open WhirLiftTerminal (jobs)
open WhirHonestAdaptiveWire (wire)
open WhirHonestAdaptiveReport (Prepared)
open WhirHonestAdaptiveReceipts (Receipts checks)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirAuxFork (Parent)
open WhirGkrExecution (muTag)
open WhirMainStages (bits)
open WhirGkrCircuit (registered)
open WhirTerminalMachine (design)
open WhirForkExecution (split)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result c.k))
    (w : World) (a : Parent) (p : WhirForkVerifier.Wire c.k) (o : WhirForkVerifier.Output c.k)


def Framed :=
  WhirHonestMainBack.Headers c.l c.z c.budget (packets c.reg) prog w

theorem prepared
    (hit : (history (step c.k) c.budget prog w).1 = .inr (some (a,p,o)))
    (pass : let _ := c.nz
            Prepared c.d c.ctx c.budget prog (wire c hl hr) w a p o)
    (rep : Base c hl hr prog w a p o)
    (safe : Ready c hl hr prog w)
    (unique : WhirUniqueScalar.Unique (step c.k) prog c.budget c.d muTag w)
    (cache : WhirForkCache.Bound c.d c.ctx (step c.k) prog c.budget w)
    : Framed c prog w := by
  intro parent body output eq
  rw [hit] at eq
  have same := (Prod.mk.inj (Option.some.inj (Sum.inr.inj eq))).1
  subst parent
  let _ := c.nz
  obtain ⟨_,anchors,_⟩ := WhirHonestAdaptiveReceipts.recover c hl hr
    (p := p) (o := o) (prog := prog) pass
  have held := WhirHonestAdaptiveDelta.held c.d c.ctx c.budget prog c.fuel
    (registered (design (jobs (wire c hl hr).stages))) cache pass.2
  exact heads (index := c.index) c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.reg c.ctx
    (groups c.left c.rl hl) (groups c.right c.rr hr) prog w a p o rep safe unique held anchors
end

end
end FormalProof4FHE.HasteBoots.WhirHonestMainHeads
