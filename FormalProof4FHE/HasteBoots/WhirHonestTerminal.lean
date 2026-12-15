module
public import FormalProof4FHE.HasteBoots.WhirHonestWeights

@[expose] public section
/-! The last sumcheck and opening use a single witness row. The
verifier state carries the scalar and weights, not the witness itself. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTerminal
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirProofLoop (Proof challenges advance Record Output execute)
open WhirContinuation (three finalWeights endInput)
open WhirSharedSumcheck (State folds dot)
open WhirSharedPath (Instance)
open WhirOodBinding (Auxiliary put)
open WhirBatchBridge (Data)
open WhirJointQueries (Nonce)
open WhirGroundQueries (answer)
open WhirHonestExecute (Result generate replay)
open WhirFinalCode (table message proof)
open WhirProofRounds (commit finish)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (inst : Instance)
    (data : Data) (beta eta : K) (p : Proof) (x : Output 2) (y z : Output 3)
    (a : ℕ → K) (w : World) (fuel : ℕ) (out : Result 1) (nonce : Nonce)

theorem terminal (valid : (put (three aux inst data beta eta p x y z) a).Correct)
    (gen : generate w aux.last.profile 3 fuel 1
      (put (three aux inst data beta eta p x y z) a) 0 z.reply.post = some out)
    (bound : p.third.msg.nextRoot = WhirHonestFinal.root w inst.commitments.ctx (table aux.last.w a))
    (pow : WhirHonestDraw.Valid w (commit (message a (challenges out.2) nonce)
      (endInput aux.last.profile z out.2)) nonce g) :
    answer (execute aux.last.profile 3 fuel 1 out.1 0 z.reply.post
      (three aux inst data beta eta p x y z).sigma) w = some out.2 ∧
    answer (finish (endInput aux.last.profile z out.2)
      (proof aux.last.w a (challenges out.2) nonce w (endInput aux.last.profile z out.2)
        inst.commitments.ctx) inst.commitments.ctx
      p.third.msg.nextRoot g aux.last.w (challenges out.2)
      (finalWeights aux inst data beta eta p x y z out.2)
      (advance 1 out.1 out.2 (three aux inst data beta eta p x y z)).sigma) w = some () := by
  obtain ⟨run,corr,len⟩ := replay w aux.last.profile 3 fuel 1
      (put (three aux inst data beta eta p x y z) a) 0 z.reply.post out valid 64
    (WhirHonestWeights.size aux inst data beta eta p x y z) gen
  refine ⟨run,?_⟩
  rw [bound,WhirFinalCode.accepted _ _ _ _ _ _ _ _ _ _ aux.last.half]
  refine ⟨pow,?_⟩
  obtain ⟨row,wt⟩ := WhirHonestExecute.rows 1 out.1 out.2 (put (three aux inst data beta eta p x y z) a)
  unfold State.Correct at corr
  rw [len,row,wt] at corr
  refine Eq.trans ?_ corr
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  rw [← WhirHonestWeights.rebuilt aux inst data beta eta p x y z out.2 i (Finset.mem_range.mp hi)]
  rfl

open WhirProofLoop (roundProgram)
open WhirProofRounds (authenticate)
open WhirContinuation (one two program)
open WhirSharedPath (initialState)
open WhirHonestPrepare (success)

def complete : Proof :=
  { p with terminal := out.1
           final := proof aux.last.w a (challenges out.2) nonce w
             (endInput aux.last.profile z out.2) inst.commitments.ctx }

theorem continuation (pre : Input) (tab : WhirGroupSlots.Table)
    (first : answer (roundProgram 0 fuel q aux.first (initialState inst data beta eta) pre p.initial
      (fun js => WhirProofProgram.base inst.groups inst.commitments inst.maskRoot tab js p.firstPath))
        w = some x)
    (second : answer (roundProgram 1 fuel q aux.second (one aux inst data beta eta p x)
      x.reply.post p.second
      (fun js => authenticate inst.commitments.ctx p.initial.msg.nextRoot 1 13 js p.secondPath))
        w = some y)
    (third : answer (roundProgram 2 fuel q aux.third (two aux inst data beta eta p x y)
      y.reply.post p.third
      (fun js => authenticate inst.commitments.ctx p.second.msg.nextRoot 2 12 js p.thirdPath))
        w = some z)
    (valid : (put (three aux inst data beta eta p x y z) a).Correct)
    (gen : generate w aux.last.profile 3 fuel 1
      (put (three aux inst data beta eta p x y z) a) 0 z.reply.post = some out)
    (bound : p.third.msg.nextRoot = WhirHonestFinal.root w inst.commitments.ctx (table aux.last.w a))
    (pow : WhirHonestDraw.Valid w (commit (message a (challenges out.2) nonce)
      (endInput aux.last.profile z out.2)) nonce g) :
    answer (program aux fuel inst data beta eta pre (complete aux inst p z a w out nonce) tab) w =
      some ⟨x,y,z,out.2⟩ := by
  obtain ⟨run,ok⟩ := terminal aux inst data beta eta p x y z a w fuel out nonce valid gen bound pow
  rw [program,success]
  refine ⟨x,first,?_⟩
  rw [success]
  refine ⟨y,second,?_⟩
  rw [success]
  refine ⟨z,third,?_⟩
  rw [success]
  refine ⟨out.2,run,?_⟩
  rw [success]
  exact ⟨(),ok,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestTerminal
