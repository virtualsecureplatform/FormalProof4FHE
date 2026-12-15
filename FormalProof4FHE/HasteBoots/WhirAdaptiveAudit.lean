module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveLink

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveAudit
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Machine bits)
open WhirRootRegistration (Registry source first second packets)
open WhirAdaptiveLink (Linked link)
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
    (lg : WhirDeltaParent.Parent → Groups gl rl) (rg : WhirDeltaParent.Parent → Groups gr rr)

variable (x y : Machine k q) (lc rc : Digest)

/-- The same extraction witnesses all circuit checks and both stage implications. -/
def Report (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let packets := packets reg
  let left := source (first reg) lg
  let right := source (second reg) rg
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
    (WhirMainRaw.Execution machineStep prog w lc fuel pr (bits pow18) x _ (packets a).left.payload →
      Linked (packets a).left lg pr machineStep prog q index w i.commitments (e.base 0) (e.base 1)) ∧
    (WhirMainRaw.Execution machineStep prog w rc fuel pr (bits pow18) y _ (packets a).right.payload →
      Linked (packets a).right rg pr machineStep prog q index w i.commitments (e.base 0) (e.base 2))

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (a,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg x y lc rc prog u a p o ∧
      WhirStageAudit.Pair l z pr fuel (packets reg) a u (history (step k) q prog u).2

def Missing :=
  let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
  {w : World | ∃ a p, ∃ o : Output k,
    (history (step k) q prog w).1 = .inr (some (a,p,o)) ∧
    ¬ WhirMuGate.Pair l z pr fuel (packets reg) a w (history (step k) q prog w).2}

def penalty (q : ℕ) :=
  risk q + (((q : ENNReal) * (1 / 2^254) + q * (1 / 2^254)) +
    (q * (1 / 2^135 + 1 / 2^140) + q * (1 / 2^135 + 1 / 2^140)))

theorem combine {base total : ENNReal} (exc : Set World)
    (hq : q ≤ 2^46) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (cap : base + (WhirRawAudit.cost l z pow18 pr q fuel attempts mode (packets reg) ctx x y lc rc +
      penalty q) + law exc ≤ total)
    (anchors : let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
               ∀ w ∉ exc, ∀ a p (o : Output k),
                 (history (step k) q prog w).1 = .inr (some (a,p,o)) →
                 WhirMuGate.Pair l z pr fuel (packets reg) a w (history (step k) q prog w).2)
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode (packets reg) pow18 q ctx
      (source (first reg) lg) (source (second reg) rg) base) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
  let st := stages l z (packets reg)
  let cfg := (WhirFinalPath.Setup.build q (setup pow18 pr q st ctx)).first.toConfig
  obtain ⟨e,se,he⟩ := WhirRawAudit.combine l z pow18 pr q fuel attempts mode (packets reg) ctx
    (source (first reg) lg) (source (second reg) rg) x y lc rc le_rfl ok
  obtain ⟨mu,sm,hm⟩ := WhirUniqueScalar.bound (step k) prog q pr muTag
  obtain ⟨cache,sc,hc⟩ := WhirForkCache.sound pr ctx (step k) prog q
  have small : q ≤ 2^128 := hq.trans (by decide)
  obtain ⟨el,sl,ol⟩ := WhirAdaptiveStage.protect (step k) prog q pr ctx index cfg l lg small hl fl
  obtain ⟨er,sr,oright⟩ := WhirAdaptiveStage.protect (step k) prog q pr ctx index cfg z rg small hr fr
  let f := mu ∪ (cache ∪ (el ∪ er))
  have sf : law f ≤ penalty q := (measure_union_le _ _).trans (add_le_add sm
    ((measure_union_le _ _).trans (add_le_add (sc.trans (WhirForkCache.numeric q small))
      ((measure_union_le _ _).trans (add_le_add sl sr)))))
  rw [← add_assoc base] at cap
  refine ⟨(e ∪ f) ∪ exc,(measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add se sf)) le_rfl).trans cap),?_⟩
  intro w out a p o hit
  simp only [Set.mem_union,not_or] at out
  obtain ⟨rep,pair,leftOk,rightOk⟩ := he w out.1.1 a p o hit
  obtain ⟨al,ar⟩ := anchors w out.2 a p o hit
  have good := out.1.2
  simp only [f,Set.mem_union,not_or] at good
  obtain ⟨nm,nc,nl,nr⟩ := good
  have unique := hm w nm
  have held := WhirLookupGroups.held ctx (registered (design (jobs st)))
    (WhirLookupRegistration.before pr fuel attempts br ks mode) pr q fuel (tail pow18 pr q fuel st ctx)
    w a p o (hc w nc) hit
  refine ⟨?_,pair⟩
  obtain ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,_,_⟩ := rep
  refine ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,?_,?_⟩
  · intro run
    have ready := ol w nl
    rw [← WhirAdaptiveStage.resized _ _ _ _ _ _ _ _ _ (packets reg a).leftWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).1
    exact link unique al (WhirRootRegistration.installed reg ctx a).1 pair.1
      (WhirAdaptiveStage.recover (packets reg a).left (source (first reg) lg)
        i zero (ready _) rfl held resL rfl entry) (leftOk run)
  · intro run
    have ready := oright w nr
    rw [← WhirAdaptiveStage.resized _ _ _ _ _ _ _ _ _ (packets reg a).rightWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).2
    exact link unique ar (WhirRootRegistration.installed reg ctx a).2 pair.2
      (WhirAdaptiveStage.recover (packets reg a).right (source (second reg) rg)
        i zero (ready _) rfl held resR rfl entry) (rightOk run)

def Budget := WhirRawAudit.cost l z pow18 pr q fuel attempts mode (packets reg) ctx x y lc rc +
  penalty q ≤ 1 / 2^81

theorem checked
    (hq : q ≤ 2^46) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc)
    (cover : WhirMuGate.Covers l z pr fuel attempts mode (packets reg))
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode (packets reg) pow18 q ctx
      (source (first reg) lg) (source (second reg) rg) (1 / 2^81)) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc (1 / 2^80) := by
  refine combine l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc ∅ hq hl hr fl fr ?_ ?_ ok
  · rw [measure_empty,add_zero]
    exact (add_le_add le_rfl budget).trans WhirRawAudit.half.le
  · exact fun _ _ a p o hit => WhirMuGate.accepted l z pr fuel attempts mode (packets reg)
      pow18 q ctx cover a p o hit

theorem localBound
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : Budget l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts
        (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg))
        (WhirLiftTerminal.jobs (stages l z (packets reg)))) reg ctx x y lc rc) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts
        (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg))
        (WhirLiftTerminal.jobs (stages l z (packets reg)))) reg ctx lg rg x y lc rc (1 / 2^80) :=
  checked l z pow18 pr q fuel attempts _ reg ctx lg rg x y lc rc hq hl hr fl fr budget
    (WhirMuGate.guarded l z pr fuel attempts mode (packets reg) _)
    (WhirStageAudit.localBound l z pr fuel attempts (WhirMuGate.audit l z pr fuel attempts mode (packets reg))
      (packets reg) pow18 q ctx (source (first reg) lg) (source (second reg) rg)
      rfl rfl hq hn hl hr fl fr)

theorem original
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z (packets reg))))
    (anchors : WhirMuGate.Certificate l z pr fuel attempts mode (packets reg))
    (draws : Certificate l z pr fuel attempts mode (packets reg))
    (budget : Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc (1 / 2^80) :=
  checked l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc hq hl hr fl fr budget
    (WhirMuGate.certified l z pr fuel attempts mode (packets reg) anchors)
    (WhirStageAudit.original l z pr fuel attempts mode
      (packets reg) pow18 q ctx (source (first reg) lg) (source (second reg) rg)
      rfl rfl hq hn hl hr fl fr prior draws)

theorem unchanged
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (budget : Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z (packets reg)))
          (publicData ctx (registered (design (jobs (stages l z (packets reg))))))
          (tail pow18 pr q fuel (stages l z (packets reg)) ctx)) +
        law (missed l z pr fuel attempts mode (packets reg) pow18 q ctx) +
        law (Missing l z pow18 pr q fuel attempts mode reg ctx)) := by
  refine combine l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
    (Missing l z pow18 pr q fuel attempts mode reg ctx) hq hl hr fl fr ?_ ?_
    (WhirStageAudit.unchanged l z pr fuel attempts mode
      (packets reg) pow18 q ctx (source (first reg) lg) (source (second reg) rg)
      rfl rfl hq hn hl hr fl fr)
  · refine add_le_add ?_ le_rfl
    rw [add_right_comm,add_right_comm (1 / 2^81 : ENNReal)]
    exact add_le_add (add_le_add ((add_le_add le_rfl budget).trans WhirRawAudit.half.le) le_rfl) le_rfl
  · intro prog w outside a p o hit
    exact Classical.byContradiction fun no => outside ⟨a,p,o,hit,no⟩

open WhirObservedAudit (extra)
open WhirFalseOpening (count observed exactObserved price)
open WhirReaderChoice (Plan)
open WhirMainStages (charge)
open WhirPriorScalars (rate)

theorem numeric (hq : q ≤ 2^46) :
    9 * extra q + 8 * penalty q ≤ 8 * (1 / 2^81) := by
  have cap : extra q ≤ extra (2^46) := by
    unfold extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
    gcongr
  have small : penalty q ≤ penalty (2^46) := by unfold penalty risk; gcongr
  refine (add_le_add (mul_le_mul_of_nonneg_left cap (by norm_num : (0 : ENNReal) ≤ 9))
    (mul_le_mul_of_nonneg_left small (by norm_num : (0 : ENNReal) ≤ 8))).trans ?_
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold penalty risk extra charge WhirVeilOffsets.cost rate WhirAuthenticatedChain.cost WhirSeedPrefix.risk
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem relative (hq : q ≤ 2^46) (maps : Plan)
    (cover : let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
             8 * WhirRawAudit.cost l z pow18 pr q fuel attempts mode (packets reg) ctx x y lc rc ≤
               9 * count q prog (observed l z pow18 pr q fuel (packets reg) x y lc rc prog maps)) :
    Budget l z pow18 pr q fuel attempts mode reg ctx x y lc rc := by
  let prog := program pow18 pr q fuel attempts mode (stages l z (packets reg)) ctx
  have paid := price l z pow18 pr q fuel (packets reg) x y lc rc prog maps
  rw [exactObserved] at paid
  have le := cover.trans (mul_le_mul_of_nonneg_left paid (by norm_num : (0 : ENNReal) ≤ 9))
  unfold Budget
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (8 : ENNReal) ≠ 0) (by finiteness)).mp
  rw [mul_add]
  exact (add_le_add le le_rfl).trans (numeric q hq)

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveAudit
