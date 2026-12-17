module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSchedule

@[expose] public section
/-! Authentication paths do not change the states used while mining. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteState
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Readers initial)
open WhirMainStages (opening)
open WhirMainChecks (third)
open WhirHonestCompleteColumns (Data)
open WhirHonestCompleteChain (second root1 root2)
open WhirHonestCompleteEnd (tree)
open WhirHonestCompleteMain (Trace edge Built)
open WhirHonestCompleteSchedule
open WhirHonestCompleteSegment (ready)
open WhirHonestCovered (Returns Enough draw read done)
open WhirHonestMining (Good cap valid winner)
open WhirHonestCompleteSearch (generated)
noncomputable section

open WhirHonestCompleteMiddle (nextState path)
open WhirHonestCompleteChain (state2 state3)
open WhirSharedSumcheck (State)
open WhirHonestStage (Result)

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K)

    (w : World)

theorem first (x : Result 1) :
    start pr grind base ctx spec msg G src x =
      WhirHonestCompleteHead.nextState (edge pr grind base) w ctx pr spec msg G src x := by
  unfold WhirHonestCompleteSchedule.start WhirHonestCompleteHead.nextState WhirHonestCompleteHead.raw WhirMainColumns.combined
  rfl

theorem step {b k d t : ℕ} (e : WhirMainFold.Edge S R q b k d t g)
    (round : ℕ) (s : State K) (x : Result k) :
    nextState e s a 0 round ctx x = nextState e s a w round ctx x := by
  have eq : WhirMainOpenings.answer (b := b) e.w (WhirProofLoop.challenges x.out.trace)
      (path e a 0 round ctx x) x.out.reply.queries =
      WhirMainOpenings.answer (b := b) e.w (WhirProofLoop.challenges x.out.trace)
      (path e a w round ctx x) x.out.reply.queries := by
    unfold WhirMainOpenings.answer WhirProofRounds.values
    rfl
  unfold nextState
  rw [eq]

theorem two (s : State K) (y : Result 4) :
    state2 pr grind base ctx 0 s a y = state2 pr grind base ctx w s a y :=
  step ctx a w _ _ _ _

theorem three (s : State K) (y z : Result 4) :
    state3 pr grind base ctx 0 s a y z = state3 pr grind base ctx w s a y z := by
  rw [state3,two pr grind base ctx a w]
  exact step ctx _ w _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteState
