module
public import FormalProof4FHE.HasteBoots.WhirHonestResponse

@[expose] public section
/-! Authenticate the generated group and mask openings and carry the
initial claim through the first sumcheck and shift. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFirst
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirHonestSource (Rows blocks mask)
open WhirHonestInitial (mixed maskClaim initial)
open WhirGroupSlots (Table)
open WhirHonestBase (opening Committed maskRoot)
open WhirSharedPath (Instance initialState)
open WhirOodBinding (Auxiliary put)
open WhirBatchBridge (Data)
open WhirProofLoop (Stage Output startResponse after roundProgram shift)
open WhirGroundQueries (answer)
open WhirProofRounds (exchange)
open WhirHonestShift (claimed)
open WhirHonestRound (Prefix)
open WhirMultiProof (extValue)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (w : World)
    (inst : Instance) (tab : Table) (a : Rows) (m : ℕ → K)
    (data : Data) (beta eta : K) (fuel : ℕ) (pre : Input) (st : Stage 2) (o : Output 2)

def path := opening w inst.commitments.ctx tab (blocks aux.first.w a aux.first.half)
  (mask aux.first.w m) o.reply.queries.unique

structure Bound : Prop where
  matrix : WhirAuxBatch.Opened (WhirEtaBase.matrix 15 a data.weights data.sent) beta
  claims : WhirInstanceFrame.Claims data beta inst.claims
  maskValue : inst.maskClaim = maskClaim m data beta
  groups : Committed w inst.commitments.ctx tab (blocks aux.first.w a aux.first.half) inst.groups
  root : inst.maskRoot = maskRoot w inst.commitments.ctx (mask aux.first.w m)

theorem carry (bound : Bound aux w inst tab a m data beta)
    (gen : WhirHonestExecute.generate w aux.first.profile 0 fuel 2
      (put (initialState inst data beta eta) (mixed a m eta)) 0 pre = some (st.checks,o.trace))
    (reply : answer (exchange aux.first.profile 0 fuel 15 106 g st.msg (after pre o)) w =
      some o.reply)
    (ood : extValue st.msg.ood = WhirCosetEvaluation.value 13 (claimed (mixed a m eta) o)
      o.reply.z) :
    let op := path aux w inst tab a m o
    let s := initialState inst data beta eta
    answer (roundProgram 0 fuel q aux.first s pre st fun js =>
      WhirProofProgram.base inst.groups inst.commitments inst.maskRoot tab js op) w = some o ∧
    (put ((shift q aux.first s st o (startResponse q aux eta op o)).next o.reply.gamma)
      (claimed (mixed a m eta) o)).Correct := by
  let s := initialState inst data beta eta
  have valid := initial a m data beta eta inst bound.matrix bound.claims bound.maskValue
  have size : s.size = 2^2 * 2^13 := by change (2:ℕ)^15 = _; decide
  have run := WhirHonestExecute.replay w aux.first.profile 0 fuel 2
    (put s (mixed a m eta)) 0 pre (st.checks,o.trace) valid (2^13) size gen
  have h : Prefix w 0 fuel q aux.first s pre st o := ⟨run.1,reply⟩
  have shape := WhirHonestRound.sampled w 0 fuel q aux.first s pre st o (by decide) (by decide) h
  constructor
  · apply WhirHonestRound.complete w 0 fuel q aux.first s pre st o _ h
    rw [bound.root]
    exact WhirHonestBase.accepted w tab (blocks aux.first.w a aux.first.half) (mask aux.first.w m)
      inst.groups inst.commitments bound.groups _ shape
  · refine WhirHonestShift.shifted aux.first s st o _ (mixed a m eta) w 0 fuel pre h size
      run.2.1 ood ?_
    intro i hit
    exact WhirHonestResponse.sampled aux.first.w aux.first.half a m eta o i w
      inst.commitments.ctx tab shape hit

end
end FormalProof4FHE.HasteBoots.WhirHonestFirst
