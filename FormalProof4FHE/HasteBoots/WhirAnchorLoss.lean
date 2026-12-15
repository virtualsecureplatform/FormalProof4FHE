module
public import FormalProof4FHE.HasteBoots.WhirStageJoint
public import FormalProof4FHE.HasteBoots.WhirWireAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAnchorLoss
open InputIndexedOracle NativeTranscript ObservationReplay OracleProgram
open NativeRootMessage (Digest)
open WhirStageReader (Spec stages planAt)
open WhirSharedMachine (shared history)
open WhirLookupRegistration (Setup Prelude)
open WhirAuxFork (Parent)
open WhirCausalVerifier (program tail setup RoundReport)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (step)
open WhirLiftTerminal (jobs)
open WhirStageLoss (branch missing runProgram)
open WhirAdaptiveAudit (Missing penalty)
open WhirRootRegistration (Registry packets source first second)
open WhirLossMass (casesOf logOf total same_history)
open WhirReviewBudget (fits)
open scoped Classical
noncomputable section

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (pr : Digest) [NeZero k]
    (q fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)

def absent :=
  (branch l z pow18 pr q fuel attempts mode (packets reg) ctx ∪
    missing l z pow18 pr q fuel attempts mode (packets reg) ctx) ∪
    Missing l z pow18 pr q fuel attempts mode reg ctx

theorem stable (w v : World)
    (eq : logOf (runProgram l z pow18 pr q fuel attempts mode (packets reg) ctx) q w =
      logOf (runProgram l z pow18 pr q fuel attempts mode (packets reg) ctx) q v)
    (h : w ∈ absent l z pow18 pr q fuel attempts mode reg ctx) :
    v ∈ absent l z pow18 pr q fuel attempts mode reg ctx := by
  rcases h with (h|h)|h
  · exact .inl (.inl (WhirPreludeObserved.stable _ _ _ _ _ _ _ _ w v eq h))
  · exact .inl (.inr (WhirStageLoss.stable l z pow18 pr q fuel attempts mode (packets reg) ctx eq h))
  right
  let p := runProgram l z pow18 pr q fuel attempts mode (packets reg) ctx
  obtain ⟨a,wire,out,hit,bad⟩ := h
  have same := same_history p q eq
  rw [same] at hit
  refine ⟨a,wire,out,hit,fun good => bad ?_⟩
  rw [← same] at good
  have agree : Agrees (shared w) (logOf p q w) := (run_replay _).truthful _
  obtain ⟨⟨x,y,pref,left⟩,⟨u,t,sub,right⟩⟩ := good
  exact ⟨⟨x,y,pref,WhirPreludeTrace.pass left agree⟩,⟨u,t,sub,WhirPreludeTrace.pass right agree⟩⟩

def allowance :=
  fits (casesOf (runProgram l z pow18 pr q fuel attempts mode (packets reg) ctx) q
    (absent l z pow18 pr q fuel attempts mode reg ctx)) (WhirStageReserve.units q n) 85

theorem allowance_iff :
    allowance l z pow18 pr q fuel attempts mode reg ctx = true ↔
      law (absent l z pow18 pr q fuel attempts mode reg ctx) ≤
        (WhirStageReserve.units q n : ENNReal) / 2^85 := by
  rw [allowance,WhirReviewBudget.fits_iff,total _ q _ (stable l z pow18 pr q fuel attempts mode reg ctx)]
  rfl

def guarded :=
  WhirLocalMachine.enforce pr fuel attempts (WhirStageAudit.audit l z pr fuel attempts
    (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg))
      (jobs (stages l z (packets reg)))

theorem guarded_empty :
    absent l z pow18 pr q fuel attempts (guarded l z pr fuel attempts mode reg) reg ctx = ∅ := by
  unfold absent
  have base := WhirStageLoss.empty_of_supported l z pow18 pr q fuel attempts
    (guarded l z pr fuel attempts mode reg) (packets reg) ctx
    (fun _ allow => WhirPreludeTrace.of_link _ _ _ _ _ (WhirLocalMachine.linked _ _ _ _ _) allow)
    (WhirStageAudit.guarded l z pr fuel attempts
      (WhirMuGate.audit l z pr fuel attempts mode (packets reg)) (packets reg) _)
  rw [base,Set.empty_union]
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨a,p,o,hit,bad⟩
  exact bad (WhirMuGate.accepted l z pr fuel attempts _ (packets reg) pow18 q ctx
    (WhirMuGate.guarded l z pr fuel attempts mode (packets reg) _) a p o hit)

theorem automatic :
    allowance l z pow18 pr q fuel attempts (guarded l z pr fuel attempts mode reg) reg ctx = true := by
  rw [allowance_iff,guarded_empty,MeasureTheory.measure_empty]
  exact zero_le

end
end FormalProof4FHE.HasteBoots.WhirAnchorLoss
