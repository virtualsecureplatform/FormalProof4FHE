module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteState
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteClear

@[expose] public section
/-! Verify each main search result before combining the four transcripts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSteps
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
open WhirHonestCompleteSegment (ready Ready)
open WhirHonestShift (claimed)
open WhirSharedSumcheck (State)
open WhirHonestStage (Result)
open WhirHonestCompleteHead (nextState)
open WhirHonestCompleteChain (state2 state3)
open WhirHonestCompleteSchedule (mid later last)
open WhirHonestCovered (Returns Enough draw read done)
open WhirHonestMining (Good cap valid winner)
open WhirHonestCompleteSearch (generated)
noncomputable section

private theorem checked {S R : Type} {q b k d t g : ℕ} (e : WhirMainFold.Edge S R q b k d t g)
    (round fuel : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : (ℕ → K) → OracleProgram.Program Digest) (w : World)
    (log : List Observation) (pos : 0 < fuel) (ok : Enough w log e.profile fuel)
    (good : Good g 267 w) (digest : (ℕ → K) → Digest) {cost : ℕ}
    (eq : ∀ src, WhirHonestRootProgram.Computes w (root src) (digest src) cost) :
    Returns w log (WhirHonestCompleteSearch.program e round fuel 267 s a pre root)
      (fun x => x.stage.msg.nonce.val < cap g 267 ∧ Ready e w round fuel s a pre digest x) := by
  intro sub
  obtain ⟨x,h,le,gen⟩ := generated e round fuel 267 s a pre root w log pos ok good digest
    (fun b => (eq b).1) sub
  exact ⟨x,h,le,ready _ _ _ _ _ _ _ _ _ _ gen⟩

def Small (g : ℕ) (tr : Trace) :=
  tr.x.stage.msg.nonce.val < cap g 267 ∧ tr.y.stage.msg.nonce.val < cap g 267 ∧
  tr.z.stage.msg.nonce.val < cap g 267 ∧ tr.nonce.val < cap g 267

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K)

    (w : World)

    (log : List Observation) (pos : 0 < fuel) (ok : Enough w log pr fuel)
    (good : Good g 267 w)

include pos ok good in
theorem firstStep :
    Returns w log (WhirHonestCompleteSchedule.first pr grind base ctx fuel spec msg a)
      (fun x => x.stage.msg.nonce.val < cap g 267 ∧
        Ready (edge pr grind base) w 0 fuel (initial (opening spec msg pr)) a msg.out.second.1
          (fun b => root1 pr grind base ctx w b) x) := by
  exact checked (edge pr grind base) 0 fuel (initial (opening spec msg pr))
    a msg.out.second.1 (rootA pr grind base ctx) w log pos ok good
    (fun b => root1 pr grind base ctx w b) (computedA pr grind base ctx w)

variable (x : Result 1) (y z : Result 4)
abbrev current := nextState (edge pr grind base) w ctx pr spec msg G src x

include pos ok good in
theorem middleStep (v : Input) :
    Returns w log (mid pr grind base ctx fuel spec msg G src a x v)
      (fun y => y.stage.msg.nonce.val < cap g 267 ∧
        Ready (second pr grind base) w 1 fuel (current pr grind base ctx spec msg G src w x)
          (claimed a x.out) v (fun b => root2 pr grind base ctx w b) y) := by
  unfold mid
  rw [WhirHonestCompleteState.first pr grind base ctx spec msg G src w]
  exact checked (second pr grind base) 1 fuel
    (current pr grind base ctx spec msg G src w x) (claimed a x.out) v (rootB pr grind base ctx)
    w log pos ok good (fun b => root2 pr grind base ctx w b)
    (computedB pr grind base ctx w)

include pos ok good in
theorem thirdStep :
    Returns w log (later pr grind base ctx fuel spec msg G src a x y)
      (fun z => z.stage.msg.nonce.val < cap g 267 ∧
        Ready (third pr grind base) w 2 fuel (state2 pr grind base ctx w
          (current pr grind base ctx spec msg G src w x) (claimed a x.out) y)
          (row2 a x y) y.out.reply.post (fun b => tree pr grind base ctx w b) z) := by
  unfold later
  rw [WhirHonestCompleteState.first pr grind base ctx spec msg G src w,
    WhirHonestCompleteState.two pr grind base ctx _ w]
  exact checked (third pr grind base) 2 fuel
    (state2 pr grind base ctx w (current pr grind base ctx spec msg G src w x) (claimed a x.out) y)
    (row2 a x y) y.out.reply.post (rootC pr grind base ctx) w log pos ok good
    (fun b => tree pr grind base ctx w b) (computedC pr grind base ctx w)

include pos ok in
theorem lastStep :
    Returns w log (last pr grind base ctx fuel spec msg G src a x y z)
      (fun out => WhirHonestExecute.generate w pr 3 fuel 3
        (WhirOodBinding.put (state3 pr grind base ctx w
          (current pr grind base ctx spec msg G src w x) (claimed a x.out) y z) (row3 a x y z))
        0 z.out.reply.post = some out) := by
  unfold last
  rw [WhirHonestCompleteState.first pr grind base ctx spec msg G src w,
    WhirHonestCompleteState.three pr grind base ctx _ w]
  exact WhirHonestQuadratic.generated _ _ _ _ _ _ _ _ _ pos ok

include good in
theorem finalStep (out : WhirHonestExecute.Result 3) :
    Returns w log (WhirProofRounds.request (WhirHonestMining.win g 267 (finalInput pr a x y z out)))
      (fun found => let n := winner found
                    n.val < cap g 267 ∧ WhirHonestDraw.Valid w (finalInput pr a x y z out) n g) := by
  intro sub
  obtain ⟨found,hit,eq⟩ := read w log _ sub
  refine ⟨found,hit,?_⟩
  rw [← eq]
  exact valid g 267 _ w good

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSteps
