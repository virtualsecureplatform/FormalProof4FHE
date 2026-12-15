module
public import FormalProof4FHE.HasteBoots.WhirStageLoss

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageJoint
open InputIndexedOracle NativeTranscript ObservationReplay OracleProgram
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package stages)
open WhirSharedMachine (shared history view)
open WhirLookupRegistration (Setup Prelude)
open WhirAuxFork (Parent)
open WhirCausalVerifier (program tail)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (step)
open WhirStageAudit (Pair)
open WhirLiftTerminal (jobs)
open WhirMultiplicity (publicData)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirStageLoss (branch missing allowance runProgram)
open WhirLiftFreeze (Source)
open WhirJointBatch (main)
open WhirStageReader (planAt)
open MeasureTheory
open scoped Classical
noncomputable section

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (pr : Digest) [NeZero k]
    (q fuel attempts : ℕ) (mode : Prelude br ks index k)
    (packets : Parent → Package l z br ks n m k) (ctx : Digest)


variable {gl gr : ℕ} (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

def Joint (extra : Set World) (bound : ENNReal) :=
  let prog := runProgram l z pow18 pr q fuel attempts mode packets ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ w ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog w).1 = .inr (some (a,p,o)) →
      WhirStageReader.Report (index := index) l z pow18 pr q fuel attempts packets ctx
        left right prog w a p o ∧
      Pair l z pr fuel packets a w (history (step k) q prog w).2 ∧
      WhirCausalVerifier.RoundReport pow18 pr q fuel (stages l z packets) ctx prog w a p o ∧ w ∉ extra

theorem priced (extra : Set World)
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    : Joint l z pow18 pr q fuel attempts mode packets ctx left right extra
      (WhirCausalVerifier.budget q n gl gr 19 1 (if pow18 then 18 else 17) +
        (q : ENNReal) * (1 / 2^133) + law ((branch l z pow18 pr q fuel attempts mode packets ctx ∪
          missing l z pow18 pr q fuel attempts mode packets ctx) ∪ extra)) := by
  let s := stages l z packets
  let prog := runProgram l z pow18 pr q fuel attempts mode packets ctx
  let B := branch l z pow18 pr q fuel attempts mode packets ctx
  let M := missing l z pow18 pr q fuel attempts mode packets ctx
  obtain ⟨e,se,he⟩ := WhirPreludeJoint.localized pow18 pr q fuel attempts mode s ctx left right hq
  obtain ⟨f,sf,hf⟩ := WhirForkCache.sound pr ctx (step k) prog q
  obtain ⟨x,sx,hx⟩ := WhirCausalStages.protect pow18 pr q fuel attempts mode s ctx left (planAt l pr) hq hl fl
  obtain ⟨y,sy,hy⟩ := WhirCausalStages.protect pow18 pr q fuel attempts mode s ctx right (planAt z pr) hq hr fr
  have stage : law (f ∪ (x ∪ y)) ≤ (q : ENNReal) * (1 / 2^133) :=
    (measure_union_le _ _).trans ((add_le_add sf
      ((measure_union_le _ _).trans (add_le_add sx sy))).trans (WhirCausalStages.extra q hq))
  refine ⟨(e ∪ (f ∪ (x ∪ y))) ∪ ((B ∪ M) ∪ extra),(measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add se stage)) le_rfl),?_⟩
  intro u outside a p o hit
  simp only [Set.mem_union,not_or] at outside
  obtain ⟨⟨ne,nf,nx,ny⟩,⟨nb,nm⟩,outsideExtra⟩ := outside
  have good : WhirPreludeTrace.Good pr fuel attempts mode (jobs s) u :=
    by_contra fun fail => nb ⟨⟨_,hit⟩,fail⟩
  obtain ⟨report,chain⟩ := he u ne good a p o hit
  refine ⟨?_,by_contra fun fail => nm ⟨a,p,o,hit,fail⟩,chain,outsideExtra⟩
  have held := WhirLookupGroups.held ctx (registered (design (jobs s)))
    (WhirLookupRegistration.before pr fuel attempts br ks mode) pr q fuel (tail pow18 pr q fuel s ctx)
    u a p o (hf u nf) hit
  obtain ⟨seen,cl,cr,metadata,w,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR⟩ := report
  refine ⟨seen,cl,cr,metadata,w,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,?_⟩
  exact WhirStageReader.both (packets a) left right dl dr
    (WhirStageAcceptance.close (s a) left (planAt l pr) _ _ (s a).left w _ zero (hx u nx) rfl held resL)
    (WhirStageAcceptance.close (s a) right (planAt z pr) _ _ (s a).right w _ zero (hy u ny) rfl held resR)

theorem extend (extra : Set World)
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (miss : law ((branch l z pow18 pr q fuel attempts mode packets ctx ∪
        missing l z pow18 pr q fuel attempts mode packets ctx) ∪ extra) ≤
        (WhirStageReserve.units q n : ENNReal) / 2^85) :
    Joint l z pow18 pr q fuel attempts mode packets ctx left right extra (1 / 2^81) := by
  obtain ⟨e,sz,good⟩ := priced l z pow18 pr q fuel attempts mode packets ctx left right extra
    dl dr hq hl hr fl fr
  exact ⟨e,sz.trans ((add_le_add le_rfl miss).trans
    (WhirStageReserve.capacity q _ (by cases pow18 <;> decide) hq hn hl hr)),good⟩

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (ok : allowance l z pow18 pr q fuel attempts mode packets ctx = true) :
    Joint l z pow18 pr q fuel attempts mode packets ctx left right ∅ (1 / 2^81) := by
  apply extend l z pow18 pr q fuel attempts mode packets ctx left right ∅ dl dr hq hn hl hr fl fr
  rw [Set.union_empty,← WhirStageLoss.allowance_iff]
  exact ok

theorem reviewed
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Joint l z pow18 pr q fuel attempts
      (WhirPreludeReview.checked pr fuel attempts (WhirStageAudit.audit l z pr fuel attempts mode packets)
        (jobs (stages l z packets))) packets ctx left right ∅ (1 / 2^81) :=
  unchanged l z pow18 pr q fuel attempts _ packets ctx left right dl dr hq hn hl hr fl fr
    (WhirStageLoss.reviewed l z pow18 pr q fuel attempts mode packets ctx)

end
end FormalProof4FHE.HasteBoots.WhirStageJoint
