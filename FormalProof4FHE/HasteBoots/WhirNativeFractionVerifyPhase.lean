module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionHashPaths

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyPhase
open WhirNativeFractionAuthBase (thenNext)
open WhirProofLoop (post roundProgram)
open WhirSharedSumcheck (State)
open WhirForkExecution (Check next)
open WhirProofRounds (exchange)
open WhirOodBinding (Edge)
open WhirGoldFour (K)
open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
noncomputable section

variable {S R : Type} {k q b d t : ℕ} (pr : Digest) (r bits draws : ℕ)
    (state : State K) (pre : Input) (st : WhirProofLoop.Stage k)
    (auth : List ℕ → Check Unit)

/-- Decompose at the point where the verifier sorts and deduplicates.
The arithmetic shift uses the original ordered positions. -/
def phase : Check (WhirProofLoop.Output k) :=
  next (WhirProofLoop.execute pr r 9 k st.checks 0 pre state.sigma) fun recs =>
  next (exchange pr r 9 bits draws 18 st.msg (post k recs pre)) fun reply =>
  .pure (some ⟨recs,reply⟩)

def validated (out : WhirProofLoop.Output k) : Check (WhirProofLoop.Output k) :=
  next (auth out.reply.queries.unique) fun _ => .pure (some out)

theorem eqRound (edge : Edge S R q b k d t 18) (profile : edge.profile = pr) :
    roundProgram r 9 q edge state pre st auth =
      next (phase pr r b t state pre st) (validated auth) := by
  rw [roundProgram,profile,phase,thenNext]
  congr 1
  funext a
  rw [thenNext]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyPhase
