module
public import FormalProof4FHE.HasteBoots.WhirHonestParentKernel
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOpening

@[expose] public section
/-! Feed the opening extracted on the joint run directly into the gate check.
The scalar argument uses an empty preparation, so all adversary prequeries
are still charged on the shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkKernel
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkExecution (Check)
open WhirRepresentative (step empty)
open WhirSharedMachine (history)
open WhirConcreteDomain (geometry)
open WhirHonestParentKernel (run valid)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (initialState suffix)
open WhirAuxMask (readRoot readClaim read_root read_claim)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pow18 : Bool) (pr : Digest) (pub : Public n m k)
  (q fuel : ℕ) (produce : Check (Parent × Wire k))

def opened (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  let joint := run pow18 pr pub q fuel produce
  let cfg := (WhirTrialCoverage.aux pr pub (geometry pow18) q).first.toConfig
  let old := oldAt (step k) joint q pr etaTag o.preEta w
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  WhirHonestAdaptiveExtraction.Direct q joint w cfg i old d o.beta o.eta

set_option maxHeartbeats 1800000 in
theorem gates :
    ∃ e : Set World, law e ≤ WhirHonestWindowBridge.directBudget q q n ∧ ∀ w ∉ e,
      ∀ a p o, (history (step k) q (run pow18 pr pub q fuel produce) w).1 =
        .inr (some (a,p,o)) → opened pow18 pr pub q fuel produce w a p o → valid pub a := by
  let z := geometry pow18
  let prep : OracleProgram.Program Unit := .pure ()
  have fresh : WhirHonestScalarScope.Fresh prep pr := by
    intro w x h
    cases h
  let joint := run pow18 pr pub q fuel produce
  let cfg := (WhirTrialCoverage.aux pr pub z q).first.toConfig
  obtain ⟨e,se,he⟩ := WhirHonestAdaptivePath.wireWindow prep pr pub.ctx (fun _ => pub)
    (step k) joint q WhirAuxMask.parse (fun _ => cfg) q (fun _ => le_refl _) fresh
  refine ⟨e,se,?_⟩
  intro w out a p o done opening x reg
  let tail := fun a p o => WhirForkExecution.next
    (WhirRepresentative.run pr pub q fuel (empty z) a p o) fun _ => .pure (some ())
  have pass := (WhirForkVerifier.segment pr pub q produce fuel tail w a p o done).2.1
  obtain ⟨h⟩ := WhirForkVerifier.replay pr pub a p (step k) joint q pass
  have usePath := he w out (.inl rfl) (Nat.zero_le q) a h.forked
    ⟨p.mult,o.batch,p.cross⟩ h.path (fun _ => 0) h.initial h.ok
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let old := oldAt (step k) joint q pr etaTag o.preEta w
  have eq : WhirAuxWire.data pr (WhirForkPath.context pr pub a) ⟨p.mult,o.batch,p.cross⟩
      h.path (fun _ => 0) = d := by
    change stage pub a p o.batch h.path.lin h.path.fold = d
    rw [h.lin,h.fold]
  have key : o.preEta = (h.path.c ++ WhirSharedPath.bytes i) ++ WhirAuxMask.frame p.root p.mask := by
    rw [← h.key,h.framed,suffix,List.append_assoc]
    rfl
  have root : readRoot o.preEta = p.root := by rw [key,read_root]
  have claim : readClaim o.preEta = WhirMultiProof.extValue p.mask := by rw [key,read_claim]
  dsimp only [WhirAuxMask.parse] at usePath
  rw [eq,h.beta,h.eta,h.key,root,claim] at usePath
  obtain ⟨wt,sg⟩ := WhirInstanceFrame.initial i.commitments old d o.beta o.eta p.root p.mask
    i.claims (WhirClaimWords.computed d o.beta p.flags)
  obtain ⟨ext,_,_,zero,gates⟩ := usePath.2 (initialState i d o.beta o.eta) rfl wt.symm sg.symm opening.1
  exact WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩ reg

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkKernel
