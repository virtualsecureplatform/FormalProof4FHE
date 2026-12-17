module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSteps
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteClear

@[expose] public section
/-! Prove that the selected main nonces generate the four verifier transcripts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteMined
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

open WhirHonestCompleteSteps

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K)

    (w : World)

set_option maxHeartbeats 950000 in
theorem mined (log : List Observation) (pos : 0 < fuel) (safe : WhirHonestCompleteClear.Safe pr fuel w log)
    (good : Good g 267 w) :
    Returns w log (mine pr grind base ctx fuel spec msg G src a)
      (fun tr => Small g tr ∧ Built pr grind base w ctx fuel spec msg G src a tr ∧
        ∀ i, tr.batch.2 - WhirVeilWire.points (WhirHonestCompleteHead.key tr.x) i ≠ 0) := by
  have ok := safe.enough
  unfold mine
  apply WhirHonestCovered.seq w log (firstStep pr grind base ctx fuel spec msg a w log pos ok good)
  intro x hx
  apply WhirHonestCovered.seq w log (WhirHonestCompleteClear.clear pr fuel w log pos safe _ (WhirHonestCompleteHead.key x))
  intro v hv
  apply WhirHonestCovered.seq w log (middleStep pr grind base ctx fuel spec msg G src a w log pos ok good x v.1)
  intro y hy
  apply WhirHonestCovered.seq w log (thirdStep pr grind base ctx fuel spec msg G src a w log pos ok good x y)
  intro z hz
  apply WhirHonestCovered.seq w log (lastStep pr grind base ctx fuel spec msg G src a w log pos ok x y z)
  intro out hout
  apply WhirHonestCovered.seq w log (finalStep pr a w log good x y z out)
  intro found h
  apply done
  exact ⟨⟨hx.1,hy.1,hz.1,h.1⟩,⟨hx.2,hv.1,⟨hy.2,hz.2,hout,h.2⟩⟩,hv.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteMined
