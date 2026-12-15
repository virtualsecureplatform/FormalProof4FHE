module
public import FormalProof4FHE.HasteBoots.WhirGuardPrice
public import FormalProof4FHE.HasteBoots.WhirAnchorLoss
public import FormalProof4FHE.HasteBoots.WhirWireAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeJoint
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

def JointAt (bound : ENNReal) :=
  let prog := runProgram l z pow18 pr q fuel attempts mode (packets reg) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (a,p,o)) →
      WhirAddressAudit.Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg x y lc rc prog u a p o ∧
      WhirStageAudit.Pair l z pr fuel (packets reg) a u (history (step k) q prog u).2 ∧
      RoundReport pow18 pr q fuel (stages l z (packets reg)) ctx prog u a p o

abbrev Joint := JointAt l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc (1 / 2^80)

theorem priced
    (hq : q ≤ 2^46) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    {bound : ENNReal}
    (cap : WhirGuardPrice.stages q n gl gr (if pow18 then 18 else 17) +
      law (WhirAnchorLoss.absent l z pow18 pr q fuel attempts mode reg ctx) +
      (WhirProbePrice.extra q + penalty q) ≤ bound) :
    JointAt l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc bound := by
  let prog := runProgram l z pow18 pr q fuel attempts mode (packets reg) ctx
  let st := stages l z (packets reg)
  let cfg := (WhirFinalPath.Setup.build q (setup pow18 pr q st ctx)).first.toConfig
  let left := fun par : WhirDeltaParent.Parent => lg par.aux
  let right := fun par : WhirDeltaParent.Parent => rg par.aux
  obtain ⟨e,se,he⟩ := WhirStageJoint.priced l z pow18 pr q fuel attempts mode (packets reg) ctx
    (source (first reg) left) (source (second reg) right)
    (Missing l z pow18 pr q fuel attempts mode reg ctx) rfl rfl hq hl hr fl fr
  obtain ⟨mu,sm,hm⟩ := WhirUniqueScalar.bound (step k) prog q pr muTag
  obtain ⟨cache,sc,hc⟩ := WhirForkCache.sound pr ctx (step k) prog q
  have small : q ≤ 2^128 := hq.trans (by decide)
  obtain ⟨el,sl,ol⟩ := WhirAdaptiveStage.protect (step k) prog q pr ctx index cfg l left small hl fl
  obtain ⟨er,sr,oright⟩ := WhirAdaptiveStage.protect (step k) prog q pr ctx index cfg z right small hr fr
  let f := mu ∪ (cache ∪ (el ∪ er))
  have sf : law f ≤ penalty q := (measure_union_le _ _).trans (add_le_add sm
    ((measure_union_le _ _).trans (add_le_add (sc.trans (WhirForkCache.numeric q small))
      ((measure_union_le _ _).trans (add_le_add sl sr)))))
  let bad := WhirFalseOpening.bad l z pow18 pr q fuel (packets reg) x y lc rc prog
  have price : law bad ≤ WhirProbePrice.extra q :=
    WhirProbePrice.price l z pow18 pr q fuel (packets reg) x y lc rc prog
  refine ⟨e ∪ (bad ∪ f),(measure_union_le _ _).trans ((add_le_add se
    ((measure_union_le _ _).trans (add_le_add price sf))).trans cap),?_⟩
  intro w out a p o hit
  simp only [Set.mem_union,not_or] at out
  obtain ⟨rep,pair,chain,anchors⟩ := he w out.1 a p o hit
  have anchor : WhirMuGate.Pair l z pr fuel (packets reg) a w (history (step k) q prog w).2 :=
    by_contra fun miss => anchors ⟨a,p,o,hit,miss⟩
  obtain ⟨al,ar⟩ := anchor
  have good := out.2.2
  simp only [f,Set.mem_union,not_or] at good
  obtain ⟨nm,nc,nl,nr⟩ := good
  have unique := hm w nm
  have held := WhirLookupGroups.held ctx (registered (design (jobs st)))
    (WhirLookupRegistration.before pr fuel attempts br ks mode) pr q fuel (tail pow18 pr q fuel st ctx)
    w a p o (hc w nc) hit
  refine ⟨?_,pair,chain⟩
  obtain ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,_,_⟩ := rep
  refine ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,?_,?_⟩
  · apply prove lg lc (bits pow18) x
    intro run
    have ready := ol w nl
    rw [← WhirAdaptiveStage.resized _ _ _ _ _ _ _ _ _ (packets reg a).leftWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).1
    exact link unique al (WhirRootRegistration.installed reg ctx a).1 pair.1
      (WhirAdaptiveStage.recover (packets reg a).left (source (first reg) left)
        i zero (ready _) rfl held resL rfl entry) (by_contra fun no => out.2.1 ⟨a,p,o,hit,pair,.inl ⟨run,no⟩⟩)
  · apply prove rg rc (bits pow18) y
    intro run
    have ready := oright w nr
    rw [← WhirAdaptiveStage.resized _ _ _ _ _ _ _ _ _ (packets reg a).rightWidth] at ready
    have entry := (WhirStageAllocation.installed (packets reg a).job (packets reg a).space
      (WhirStageReader.check _ (packets reg a).left.payload)
      (WhirStageReader.check _ (packets reg a).right.payload)
      (WhirStageReader.lift (packets reg a).left) (WhirStageReader.lift (packets reg a).right)).2
    exact link unique ar (WhirRootRegistration.installed reg ctx a).2 pair.2
      (WhirAdaptiveStage.recover (packets reg a).right (source (second reg) right)
        i zero (ready _) rfl held resR rfl entry) (by_contra fun no => out.2.1 ⟨a,p,o,hit,pair,.inr ⟨run,no⟩⟩)

theorem unchanged
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (ok : allowance l z pow18 pr q fuel attempts mode reg ctx = true) :
    Joint l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc := by
  apply priced l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc hq hl hr fl fr
  have miss := (WhirAnchorLoss.allowance_iff l z pow18 pr q fuel attempts mode reg ctx).mp ok
  have base := (add_le_add (le_refl (WhirGuardPrice.stages q n gl gr (if pow18 then 18 else 17)))
    miss).trans (WhirStageReserve.capacity q _ (by cases pow18 <;> decide) hq hn hl hr)
  exact (add_le_add base (WhirProbeAudit.numeric q hq)).trans WhirRawAudit.half.le

open WhirRootRegistration (root)
open WhirWireAudit (prog release Report checks release_iff receipts command_floor)
open WhirWirePrelude (extend)
open WhirPacketMass (logOf)
variable (wl : (a : Parent) → WhirMainWire.Wire (lg (root a)))
    (wr : (a : Parent) → WhirMainWire.Wire (rg (root a)))

theorem wireAt
    (hq : q ≤ 2^46)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    {bound : ENNReal} (cap : gl ≤ 2^64 → gr ≤ 2^64 → WhirGuardPrice.price q n gl gr pow18 ≤ bound) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    ∃ exc : Set World, law exc ≤ bound ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o) →
        Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg run w a p o ∧
          WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 ∧
          RoundReport pow18 pr q fuel (stages l z (packets reg)) ctx run w a p o := by
  by_cases fit : (gl + gr) * 21 + 40 ≤ q
  case neg =>
    intro run
    refine ⟨∅,by rw [measure_empty]; exact zero_le,?_⟩
    intro w _ a p o ok
    exact (fit (command_floor l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
      w a p o ok)).elim
  have hl : gl ≤ 2^64 := by omega
  have hr : gr ≤ 2^64 := by omega
  let check := checks l z pow18 pr q fuel reg lg rg x y lc rc wl wr
  obtain ⟨exc,sz,sound⟩ := priced (bound := bound) l z pow18 pr q fuel attempts
    (WhirAnchorLoss.guarded l z pr fuel attempts (extend mode check) reg)
    reg ctx lg rg x y lc rc hq hl hr fl fr
    (by rw [WhirAnchorLoss.guarded_empty,measure_empty,add_zero]; exact cap hl hr)
  intro run
  refine ⟨exc,sz,?_⟩
  intro w out a p o ok
  have hit := ((release_iff l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o).mp ok).1
  obtain ⟨left,right⟩ := receipts l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o ok
  obtain ⟨rep,pair,chain⟩ := sound w out a p o hit
  obtain ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,safe,resL,resR,ol,oright⟩ := rep
  exact ⟨⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,safe,resL,resR,
    ol left,oright right⟩,pair,chain⟩

/-- Existing wire release, including the four-round chain at the original bound. -/
theorem wire
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o) →
        Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg run w a p o ∧
          WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 ∧
          RoundReport pow18 pr q fuel (stages l z (packets reg)) ctx run w a p o := by
  exact wireAt l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr hq fl fr
    (WhirGuardPrice.wide pow18 hq hn)

end
end FormalProof4FHE.HasteBoots.WhirProbeJoint
