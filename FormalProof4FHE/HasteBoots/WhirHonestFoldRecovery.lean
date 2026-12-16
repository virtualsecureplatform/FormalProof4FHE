module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldStage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldRecovery
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageWire
open WhirStageLedger (InLedger discharged)
open WhirStageExecution (Trace receipts)
open WhirForkExecution (Passed)
open WhirSharedMachine (history)
open WhirGkrBooks (Located schema)
open WhirLiftFreeze (Source Result)
open WhirLiftTerminal (Stage fill)
open WhirLookupRegistration (Setup)
open WhirJointBatch (Measured main)
open WhirJointWeights (compress)
open WhirAgreement (mix)
open WhirLiftBatch (unblind)
open WhirLiftCache (words)
open WhirMerkleCache (cache)
open WhirDeltaParent (child)
open WhirOtp (Memory wire)
open WhirCausalStages (Plan)
open WhirCacheAgreement (Commitments All)
open WhirLiftPhysical (tables)
open WhirJointSource (physical)
open WhirGkrTree (Identity)
noncomputable section

open WhirStageAllocation (Allocated Mask mask matching)
open WhirStageAcceptance (Pads Closes asPlan)
open WhirRowReplay (stride)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)

open scoped Classical
open WhirStageReader (Spec Branch read pre lift check Sampled parsed lengthAt)
open WhirAdaptiveMemory (Available)
open WhirStageTrial (Safe)
open WhirDeltaParent (Parent)
open WhirLiftCache (Groups)

variable {s br ks : Setup} {n m k g r t p size : ℕ}
    {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pr ctx : Digest) (index : ℕ) (cfg : WhirOodBinding.Config 15 2 13 106 size)
    (L : ℕ) (reader : Input → Batch r t)

open WhirAdaptiveStage (actual Recovered)
open WhirHonestFoldStage (Local)
open WhirHonestStagePairBound (Correct)

variable {c : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}
    {spec : Spec data.shape.extra r} (b : Branch c data spec)
    (src : Source s g r 18 228 19 1)

variable {step start q pr ctx index cfg} {u : World} {comm : Commitments}
    {late : WhirMultiProof.Cache} {packData : WhirBatchBridge.Data}
    {beta : K} {mask : WhirBatchBridge.Mask}

theorem recover {stage : Stage br ks n m k} {aux : Memory}
    (e : WhirEtaBase.Extraction ((WhirBatchBridge.packet comm late packData beta mask).frame cfg))
    (zero : ∀ j, ((WhirMultiplicity.circuit (WhirGkrCircuit.spec
      (WhirTerminalCircuit.built (fill stage).layout))).equations j).value (e.base 0) (e.base 3) = 0)
    (localOK : Local (g := g) step start q pr ctx index cfg spec u)
    (correct : Correct src.groups step start q pr ctx index cfg spec u)
    (domain : comm.ctx = ctx) (held : All comm late (cache step start q u))
    (result : Result src pr step start q index u comm c data (lift b) (e.base 0) aux)
    (code : src.code = main) (entry : InLedger stage (check spec b.payload).ts b.payload.rhs) :
    Recovered b src pr step start q index u comm (e.base 0) aux := by
  obtain ⟨rd,safe,agree⟩ := localOK src.groups correct b.payload (e.base 0)
  obtain ⟨par,fst,last,loc,ok⟩ := WhirStageAcceptance.close stage src
    (asPlan spec.book spec.j (lengthAt spec pr) rd) c data (lift b) e aux zero safe domain held result
    spec.book spec.j (lengthAt spec pr) rd
    b.reg b.payload.values rfl code rfl spec.plain
  refine ⟨par,fst,last,loc,?_⟩
  intro desc layout pref run ga be word inner
  obtain ⟨len,pkt⟩ := parsed spec b.payload run ga
  obtain ⟨fuel,h⟩ := run
  obtain ⟨drawG,drawB,_⟩ := receipts pr fuel b.payload.head b.payload.values b.payload.cross
    b.payload.middle b.payload.suffix h
  obtain ⟨_,_,dg,_⟩ := drawG
  obtain ⟨_,_,db,_⟩ := drawB
  have gp := (WhirRowReplay.extension pr tag dg).2
  have bp := (WhirRowReplay.extension pr betaTag db).2
  have av : Available step start q pr ctx index cfg u (pre spec b.payload) (e.base 0) := by
    refine ⟨par,comm,late,packData,beta,mask,e,loc.1,loc.2.2.1,pref.trans ?_,domain,loc.2.1,held,rfl⟩
    have gsub : b.payload.head ++ rowFrame spec.shape b.payload.values <+: b.payload.out.gamma.1 :=
      gp ▸ List.take_prefix _ _
    have bsub : b.payload.out.gamma.1 ++ crossFrame spec.shape b.payload.cross <+: b.payload.out.beta.1 :=
      bp ▸ List.take_prefix _ _
    exact gsub.trans ((List.prefix_append _ _).trans (bsub.trans (List.prefix_append _ _)))
  have eq := matching spec.book spec.alloc spec.off spec.cap b.payload.values b.payload.cross
    b.payload.out.gamma.2 b.payload.out.beta.2 b.payload.out.fold.xs b.payload.rhs
    (read spec pr (pre spec b.payload)) rfl pkt be
  unfold check at entry
  rw [eq] at entry
  have pass := ok desc layout b.payload.head b.payload.cross b.payload.middle b.payload.suffix fuel
    b.payload.out b.payload.rhs pref h len
  have same : rd (pre spec b.payload) = actual (read spec pr) (e.base 0) (pre spec b.payload) :=
    agree ⟨fuel,h⟩ ga be av
  unfold pre at same
  rw [same] at pass
  exact pass pkt be ⟨rfl,fun _ => rfl⟩ word entry inner

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldRecovery
