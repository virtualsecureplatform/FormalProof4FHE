module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteHead
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteEnd

@[expose] public section
/-! Carry the first corrected claim through the remaining main rounds. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteChain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State)
open WhirOodBinding (put)
open WhirProofLoop (challenges)
open WhirHonestStage (Result)
open WhirJointQueries (Nonce)
open WhirGroundQueries (answer)
open WhirForkExecution (next)
open WhirMainInner (Readers schedule)
open WhirMainWire (Cursor middle)
open WhirMainChecks (third)
open WhirHonestCompleteHead (Tail)
open WhirHonestCompleteMiddle (root path nextState carry)
open WhirHonestCompleteSegment (Ready)
open WhirHonestCompleteEnd (tree opening transcript last)
open WhirHonestShift (claimed)
open WhirHonestPrepare (success)
noncomputable section

variable {S R : Type} {q g : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ) (w : World)
    (s : State K) (a : ℕ → K) (pre : Input) (y z : Result 4)
    (out : WhirHonestExecute.Result 3) (nonce : Nonce)

abbrev second := (schedule pr grind base).second
abbrev root1 := root (second pr grind base) a w 1 ctx
abbrev root2 := root (third pr grind base) a w 2 ctx
abbrev state2 := nextState (second pr grind base) s a w 1 ctx y
abbrev state3 := nextState (third pr grind base) (state2 pr grind base ctx w s a y)
  (claimed a y.out) w 2 ctx z

def tail : Tail :=
  ⟨y.stage,path (second pr grind base) a w 1 ctx y,
    z.stage,path (third pr grind base) (claimed a y.out) w 2 ctx z,out.1,
    opening pr grind base ctx w (claimed (claimed a y.out) z.out) z.out.reply.post out nonce⟩

def verifyTail (t : Tail) (x : Cursor) :=
  next (middle ctx fuel (second pr grind base) 1 t.second t.op1 x) fun v =>
  next (middle ctx fuel (third pr grind base) 2 t.third t.op2 v) fun u =>
    WhirMainWire.last ctx fuel pr grind base t.polys t.final u

structure Generated : Prop where
  one : Ready (second pr grind base) w 1 fuel s a pre
    (fun b => root2 pr grind base ctx w b) y
  two : Ready (third pr grind base) w 2 fuel (state2 pr grind base ctx w s a y)
    (claimed a y.out) y.out.reply.post (fun b => tree pr grind base ctx w b) z
  final : WhirHonestExecute.generate w pr 3 fuel 3
    (put (state3 pr grind base ctx w s a y z) (claimed (claimed a y.out) z.out)) 0 z.out.reply.post =
    some out
  pow : WhirHonestDraw.Valid w (WhirMainOpenings.commit (WhirHonestCompletePolynomial.message
    (claimed (claimed a y.out) z.out) (challenges out.2) nonce)
    (transcript pr z.out.reply.post out)) nonce g

theorem size {b k d t : ℕ} (e : WhirMainFold.Edge S R q b k d t g)
    (round : ℕ) (r : Result k) :
    (nextState e s a w round ctx r).size = s.size / 2^k :=
  WhirHonestWeights.length k r.stage.checks r.out.trace s

set_option maxHeartbeats 700000 in
theorem accepted (sz : s.size = 2^17) (ok : (put s a).Correct)
    (gen : Generated pr grind base ctx fuel w s a pre y z out nonce) :
    answer (verifyTail pr grind base ctx fuel (tail pr grind base ctx w a y z out nonce)
      ⟨s,pre,root1 pr grind base ctx w a⟩) w = some () := by
  have sy : (state2 pr grind base ctx w s a y).size = 2^13 := by
    rw [state2,size,sz]
    decide
  have sz' : (state3 pr grind base ctx w s a y z).size = 2^9 := by
    rw [state3,size,sy]
    decide
  obtain ⟨h1,c1⟩ := carry _ _ _ _ _ _ _ _ _ (by decide) sz ok gen.one
  obtain ⟨h2,c2⟩ := carry _ _ _ _ _ _ _ _ _ (by decide) sy c1 gen.two
  rw [verifyTail,success]
  refine ⟨_,h1,?_⟩
  rw [success]
  exact ⟨_,h2,last pr grind base ctx fuel w _ _ _ out nonce sz' c2 gen.final gen.pow⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteChain
