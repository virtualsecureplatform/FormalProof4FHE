module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePath
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReport

@[expose] public section
/-! Apply gate verification to the very same branch and opening as the
WHIR recovery theorem. The selected verifier may use all of preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOpening
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirTerminalMachine (design)
open WhirLiftTerminal (jobs)
open WhirGkrCircuit (registered)
open WhirMultiplicity (publicData)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output stage inst)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (initialState suffix)
open WhirAuxMask (readRoot readClaim read_root read_claim)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveReport (config Gate prepared)
open WhirHonestAdaptiveExtraction (Direct)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirLifetimeSearch (path)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

def opened (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  let s := choose (answer pre w)
  let pub := publicData ctx (registered (design (jobs s.stages)))
  let joint := program pow18 pr ctx q pre choose
  let old := oldAt (step k) joint q pr etaTag o.preEta w
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  Direct q joint w (config pow18 pr ctx q s.stages) i old d o.beta o.eta

theorem gatesWindow (cap : ℕ) (guarded : WhirHonestScalarScope.Fresh pre pr) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ WhirHonestWindowBridge.budget q cap n ∧ ∀ w ∉ e,
      WhirHonestWindowScalar.Fits pre q cap (step k) (program pow18 pr ctx q pre choose) w →
      let s := choose (answer pre w)
      let joint := program pow18 pr ctx q pre choose
      ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
        opened pow18 pr ctx q pre choose w a p o → Gate pow18 pr ctx q joint s w a p o := by
  let family := fun x => publicData ctx (registered (design (jobs (choose x).stages)))
  let cfg := fun x => config pow18 pr ctx q (choose x).stages
  obtain ⟨e,se,he⟩ := WhirHonestAdaptivePath.wireWindow pre pr ctx family (step k)
    (program pow18 pr ctx q pre choose) q WhirAuxMask.parse cfg cap (fun _ => le_refl _) guarded
  refine ⟨e,se.trans (WhirHonestWindowBridge.directBudget_le q cap n hq),?_⟩
  intro w out fit s joint a p o done opening
  let pub := {family (answer pre w) with ctx := ctx}
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let old := oldAt (step k) joint q pr etaTag o.preEta w
  have le : (path pre w).length ≤ q := by
    have full := ((WhirPrefixCongruence.done q _).mp done).1
    unfold joint program at full
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append] at full
    exact (Nat.le_add_right _ _).trans full
  have pass := (prepared pow18 pr ctx q pre choose done).2
  obtain ⟨h⟩ := WhirForkVerifier.replay pr pub a p (step k) joint q pass
  have usePath := he w out fit le a h.forked ⟨p.mult,o.batch,p.cross⟩ h.path (fun _ => 0) h.initial h.ok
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
  obtain ⟨held,accepts⟩ := usePath
  obtain ⟨wt,sg⟩ := WhirInstanceFrame.initial i.commitments old d o.beta o.eta p.root p.mask
    i.claims (WhirClaimWords.computed d o.beta p.flags)
  obtain ⟨valid,_,_,_,group⟩ := opening
  exact ⟨fun j => (WhirGroupSlots.authenticated _ held group j).1,
    accepts (initialState i d o.beta o.eta) rfl wt.symm sg.symm valid⟩

theorem gates (guarded : Guarded pre) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ WhirGateTransfer.budget q n ∧ ∀ w ∉ e,
      let s := choose (answer pre w)
      let joint := program pow18 pr ctx q pre choose
      ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
        opened pow18 pr ctx q pre choose w a p o → Gate pow18 pr ctx q joint s w a p o := by
  obtain ⟨e,se,he⟩ := gatesWindow pow18 pr ctx q pre choose q (WhirHonestScalarScope.guarded guarded) hq
  exact ⟨e,se.trans (WhirHonestWindowBridge.leBudget q n),fun w out => he w out (.inl rfl)⟩

open WhirMultiplicity (prepare)
open WhirLookupRegistration (before)
open WhirConcreteDomain (geometry)

theorem machineWindow (cap : ℕ) (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ WhirHonestWindowBridge.budget q cap n +
        WhirRoundChain.price q (if pow18 then 18 else 17) ∧ ∀ w ∉ e,
      WhirHonestWindowScalar.Fits pre q cap (step k) (program pow18 pr ctx q pre choose) w →
      let s := choose (answer pre w)
      let joint := program pow18 pr ctx q pre choose
      ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
        Gate pow18 pr ctx q joint s w a p o ∧
        WhirCausalVerifier.RoundReport pow18 pr q s.fuel s.stages ctx joint w a p o := by
  let pick : X → WhirHonestJointPlan.Setup n m k (if pow18 then 18 else 17) := fun x =>
    let s := choose x
    let reg := registered (design (jobs s.stages))
    ⟨publicData ctx reg,geometry pow18,s.fuel,
      prepare reg (before pr s.fuel s.attempts br ks s.mode)⟩
  obtain ⟨e,se,he⟩ := gatesWindow pow18 pr ctx q pre choose cap (WhirHonestScalarScope.guarded guarded) (hq.trans (by decide))
  obtain ⟨f,sf,hf⟩ := WhirHonestAdaptiveExtraction.direct pre pick pr ctx q (geometry pow18) guarded hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w out fit s joint a p o done
  obtain ⟨ev,r,hit,chain⟩ := hf w (fun h => out (.inr h)) a p o done
  exact ⟨he w (fun h => out (.inl h)) fit a p o done ev,r,hit.2,chain⟩

theorem machine (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ WhirGateTransfer.budget q n +
        WhirRoundChain.price q (if pow18 then 18 else 17) ∧ ∀ w ∉ e,
      let s := choose (answer pre w)
      let joint := program pow18 pr ctx q pre choose
      ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
        Gate pow18 pr ctx q joint s w a p o ∧
        WhirCausalVerifier.RoundReport pow18 pr q s.fuel s.stages ctx joint w a p o := by
  obtain ⟨e,se,he⟩ := machineWindow pow18 pr ctx q pre choose q guarded hq
  exact ⟨e,se.trans (add_le_add (WhirHonestWindowBridge.leBudget q n) le_rfl),fun w out => he w out (.inl rfl)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOpening
