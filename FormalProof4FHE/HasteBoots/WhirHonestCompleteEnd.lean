module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePolynomial

@[expose] public section
/-! Verify the last three sumcheck messages and the main folded polynomial. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteEnd
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State)
open WhirOodBinding (put)
open WhirProofLoop (challenges advance post)
open WhirHonestExecute (Result generate replay)
open WhirMainOpenings (commit)
open WhirJointQueries (Nonce)
open WhirGroundQueries (answer)
open WhirMainInner (Readers schedule)
open WhirHonestCompletePolynomial (message proof table accepted)
open WhirHonestCompleteLast (root)
noncomputable section

variable {S R : Type} {q g : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ) (w : World)
    (s : State K) (a : ℕ → K) (pre : Input) (out : Result 3) (nonce : Nonce)

abbrev omega := (schedule pr grind base).last.w
def transcript : Transcript := ⟨post 3 out.2 pre,pr⟩
def tree := root w ctx (table (omega pr grind base) a)
def opening := proof (omega pr grind base) a (challenges out.2) nonce w (transcript pr pre out) ctx

theorem last (sz : s.size = 2^9) (ok : (put s a).Correct)
    (gen : generate w pr 3 fuel 3 (put s a) 0 pre = some out)
    (pow : WhirHonestDraw.Valid w (commit (message a (challenges out.2) nonce)
      (transcript pr pre out)) nonce g) :
    answer (WhirMainWire.last ctx fuel pr grind base out.1
      (opening pr grind base ctx w a pre out nonce)
      ⟨s,pre,tree pr grind base ctx w a⟩) w = some () := by
  obtain ⟨run,good,len⟩ := replay w pr 3 fuel 3 (put s a) 0 pre out ok 64 sz gen
  rw [WhirMainWire.last,WhirHonestPrepare.success]
  refine ⟨out.2,run,?_⟩
  apply (accepted (omega pr grind base) a (challenges out.2) nonce w
    (transcript pr pre out) ctx g _ _ (schedule pr grind base).last.half).mpr
  refine ⟨pow,?_⟩
  unfold WhirSharedSumcheck.State.Correct at good
  rw [len,WhirHonestShift.state_eq] at good
  exact good

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteEnd
