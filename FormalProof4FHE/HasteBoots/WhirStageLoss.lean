module
public import FormalProof4FHE.HasteBoots.WhirStageReserve

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageLoss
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
open WhirLossMass (casesOf logOf total same_history)
open WhirReviewBudget (fits mass)
open scoped Classical
noncomputable section

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (pr : Digest) [NeZero k]
    (q fuel attempts : ℕ) (mode : Prelude br ks index k)
    (packets : Parent → Package l z br ks n m k) (ctx : Digest)

abbrev runProgram := program pow18 pr q fuel attempts mode (stages l z packets) ctx

def branch := WhirPreludeObserved.loss pr fuel attempts mode (jobs (stages l z packets)) q
  (publicData ctx (registered (design (jobs (stages l z packets)))))
  (tail pow18 pr q fuel (stages l z packets) ctx)

/-- A missing draw matters only on an accepted path. Inspect the full history. -/
def missing : Set World :=
  let p := runProgram l z pow18 pr q fuel attempts mode packets ctx
  {w | ∃ a wire out, (history (step k) q p w).1 = .inr (some (a,wire,out)) ∧
    ¬ Pair l z pr fuel packets a w (logOf p q w)}

theorem stable {w v : World}
    (eq : logOf (runProgram l z pow18 pr q fuel attempts mode packets ctx) q w =
      logOf (runProgram l z pow18 pr q fuel attempts mode packets ctx) q v)
    (h : w ∈ missing l z pow18 pr q fuel attempts mode packets ctx) :
    v ∈ missing l z pow18 pr q fuel attempts mode packets ctx := by
  let p := runProgram l z pow18 pr q fuel attempts mode packets ctx
  obtain ⟨a,wire,out,hit,bad⟩ := h
  rw [same_history p q eq] at hit
  refine ⟨a,wire,out,hit,fun good => bad ?_⟩
  rw [← eq] at good
  have agree : Agrees (shared w) (logOf p q w) := (run_replay _).truthful _
  obtain ⟨⟨left,gl,bl⟩,⟨right,gr,br'⟩⟩ := good
  exact ⟨⟨WhirPreludeTrace.pass left agree,gl,bl⟩,⟨WhirPreludeTrace.pass right agree,gr,br'⟩⟩

def allowance :=
  fits (casesOf (runProgram l z pow18 pr q fuel attempts mode packets ctx) q
    (branch l z pow18 pr q fuel attempts mode packets ctx ∪
      missing l z pow18 pr q fuel attempts mode packets ctx)) (WhirStageReserve.units q n) 85

theorem allowance_iff :
    allowance l z pow18 pr q fuel attempts mode packets ctx = true ↔
    let B := branch l z pow18 pr q fuel attempts mode packets ctx
    let M := missing l z pow18 pr q fuel attempts mode packets ctx
    law (B ∪ M) ≤ (WhirStageReserve.units q n : ENNReal) / 2^85 := by
  rw [allowance,WhirReviewBudget.fits_iff]
  dsimp only
  rw [total (runProgram l z pow18 pr q fuel attempts mode packets ctx) q _ ?_]
  · rfl
  intro w v eq h
  rcases h with h | h
  · exact .inl (WhirPreludeObserved.stable _ _ _ _ _ _ _ _ w v eq h)
  · exact .inr (stable l z pow18 pr q fuel attempts mode packets ctx eq h)

open WhirStageAudit (audit Covers accepted)
open WhirLookupRegistration (Allowed released)
open WhirPreludeObserved (guardMode condition)
open WhirPreludeTrace (Good)

theorem empty_of_supported
    (evidence : ∀ w, Allowed pr fuel attempts br ks mode w →
      Good pr fuel attempts mode (jobs (stages l z packets)) w)
    (draws : Covers l z pr fuel attempts mode packets) :
    branch l z pow18 pr q fuel attempts mode packets ctx ∪
    missing l z pow18 pr q fuel attempts mode packets ctx = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w (⟨⟨x,hit⟩,bad⟩|⟨a,p,o,hit,bad⟩)
  · have ok := WhirForkVerifier.completed q _ w x hit
    unfold WhirMachineTransfer.original WhirForkVerifier.pipeline at ok
    obtain ⟨_,boot,_⟩ := WhirForkExecution.split ok
    unfold WhirMultiplicity.prepare at boot
    obtain ⟨_,pre,_⟩ := WhirForkExecution.split boot
    exact bad (evidence w (released _ _ _ _ _ _ pre).1)
  · exact bad (accepted l z pr fuel attempts mode packets pow18 q ctx draws a p o hit)

/-- Discharge the integer test without enumerating histories. -/
theorem supported
    (evidence : ∀ w, Allowed pr fuel attempts br ks mode w →
      Good pr fuel attempts mode (jobs (stages l z packets)) w)
    (draws : Covers l z pr fuel attempts mode packets) :
    allowance l z pow18 pr q fuel attempts mode packets ctx = true := by
  apply (allowance_iff l z pow18 pr q fuel attempts mode packets ctx).mpr
  have empty := empty_of_supported l z pow18 pr q fuel attempts mode packets ctx evidence draws
  dsimp only
  rw [empty,MeasureTheory.measure_empty]
  exact zero_le

theorem reviewed :
    allowance l z pow18 pr q fuel attempts
      (WhirPreludeReview.checked pr fuel attempts (audit l z pr fuel attempts mode packets)
        (jobs (stages l z packets))) packets ctx = true := by
  rw [WhirPreludeReview.same]
  apply supported
  · intro w allow
    exact ((condition _ _ _ _ _ w).mp allow).2
  · intro w obs a b hit
    obtain ⟨allow,raw⟩ := released _ _ _ _ _ _ hit
    have h := ((condition _ _ _ _ _ w).mp allow).1
    exact WhirStageAudit.exactTest l z pr fuel attempts mode packets raw h.2

theorem enforced :
    allowance l z pow18 pr q fuel attempts
      (WhirLocalMachine.enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (jobs (stages l z packets))) packets ctx = true := by
  apply supported _ _ _ _ _ _ _ _ _ _ _ (WhirStageAudit.guarded l z pr fuel attempts mode packets _)
  intro w allow
  exact WhirPreludeTrace.of_link _ _ _ _ _ (WhirLocalMachine.linked _ _ _ _ _) allow

end
end FormalProof4FHE.HasteBoots.WhirStageLoss
