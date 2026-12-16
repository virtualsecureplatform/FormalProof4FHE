module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldBudget
public import FormalProof4FHE.HasteBoots.WhirProbeJoint

@[expose] public section
/-! Use the selected stage guarantees on the joint command log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldLink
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

def Safe {index : ℕ} {width r g sz : ℕ} (spec : Spec width r)
    (groups : WhirDeltaParent.Parent → Groups g r)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (cfg : WhirOodBinding.Config 15 2 13 106 sz) (w : World) :=
  Correct groups (step k) prog q pr ctx index cfg spec w ∧
  Local (g := g) (step k) prog q pr ctx index cfg spec w

omit [NeZero k] in
private theorem resize {index : ℕ} {width width' r g sz : ℕ} (spec : Spec width r)
    (groups : WhirDeltaParent.Parent → Groups g r)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (cfg : WhirOodBinding.Config 15 2 13 106 sz) (w : World) (eq : width = width') :
    Safe (index := index) pr q ctx (WhirStageReader.resize spec eq) groups prog cfg w =
      Safe (index := index) pr q ctx spec groups prog cfg w := by
  subst width'
  rfl

variable (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (w : World) (a : Parent) (p : Wire k) (o : Output k)

def Ready {index : ℕ} :=
  let cfg := config pow18 pr ctx q (stages l z (packets reg))
  Safe (index := index) pr q ctx l (fun par => lg par.aux) prog cfg w ∧
  Safe (index := index) pr q ctx z (fun par => rg par.aux) prog cfg w

theorem assemble
    (hit : (history (step k) q prog w).1 = .inr (some (a,p,o)))
    (rep : WhirCausalVerifier.Report (index := index) pow18 pr q fuel attempts
      (stages l z (packets reg)) ctx (source (first reg) (fun par => lg par.aux))
      (source (second reg) (fun par => rg par.aux)) prog w a p o)
    (safe : Ready (index := index) l z pow18 pr q reg ctx lg rg prog w)
    (unique : WhirUniqueScalar.Unique (step k) prog q pr muTag w)
    (held : WhirCacheAgreement.All (WhirForkCache.commits ctx a)
      (WhirCacheAgreement.oldAt (step k) prog q pr WhirSharedSumcheck.etaTag o.preEta w)
      (WhirMerkleCache.cache (step k) prog q w))
    (pair : WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q prog w).2)
    (anchors : WhirMuGate.Pair l z pr fuel (packets reg) a w (history (step k) q prog w).2)
    (sound : w ∉ WhirFalseOpening.bad l z pow18 pr q fuel (packets reg) x y lc rc prog) :
    WhirAddressAudit.Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg x y lc rc prog w a p o := by
  let left := fun par : WhirDeltaParent.Parent => lg par.aux
  let right := fun par : WhirDeltaParent.Parent => rg par.aux
  obtain ⟨al,ar⟩ := anchors
  obtain ⟨ol,oright⟩ := safe
  obtain ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,st,resL,resR⟩ := rep
  refine ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,st,resL,resR,?_,?_⟩
  · apply prove lg lc (bits pow18) x
    intro run
    have ready := ol
    rw [← resize (index := index) pr q ctx _ _ _ _ _ (packets reg a).leftWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).1
    exact link unique al (WhirRootRegistration.installed reg ctx a).1 pair.1
      (recover (packets reg a).left (source (first reg) left)
        i zero ready.2 ready.1 rfl held resL rfl entry) (by_contra fun no => sound ⟨a,p,o,hit,pair,.inl ⟨run,no⟩⟩)
  · apply prove rg rc (bits pow18) y
    intro run
    have ready := oright
    rw [← resize (index := index) pr q ctx _ _ _ _ _ (packets reg a).rightWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).2
    exact link unique ar (WhirRootRegistration.installed reg ctx a).2 pair.2
      (recover (packets reg a).right (source (second reg) right)
        i zero ready.2 ready.1 rfl held resR rfl entry) (by_contra fun no => sound ⟨a,p,o,hit,pair,.inr ⟨run,no⟩⟩)

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldLink
