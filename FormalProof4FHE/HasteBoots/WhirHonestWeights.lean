module
public import FormalProof4FHE.HasteBoots.WhirHonestExecute
public import FormalProof4FHE.HasteBoots.WhirContinuation

@[expose] public section
/-! Recover the verifier's final weights from its three actual shifts
and terminal fold, independently of polynomial or path validity. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWeights
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirProofLoop (Stage Output Proof challenges advance Record shift saved)
open WhirContinuation (one two three finalWeights)
open WhirFinalWeights (sequential reconstruction)
open WhirSharedSumcheck (State folds)
open WhirSharedPath (Instance initialState)
open WhirOodBinding (Auxiliary Edge)
open WhirInstanceFrame (weights)
open WhirBatchBridge (Data)
noncomputable section

variable {S R : Type} {q g : ℕ}

theorem step {b k d t : ℕ} (edge : Edge S R q b k d t g) (s : State K)
    (st : Stage k) (o : Output k) (resp : Fin (2^b) → K) :
    ((shift q edge s st o resp).next o.reply.gamma).weight =
      (saved q edge s st o resp).apply d (folds (List.ofFn (challenges o.trace)) s.weight) := by
  rw [WhirFinalWeights.next,← (WhirHonestExecute.rows k st.checks o.trace s).2]
  rfl

variable (aux : Auxiliary S R q g) (inst : Instance) (data : Data) (beta eta : K)
    (p : Proof) (x : Output 2) (y z : Output 3) (last : Record 1)

theorem rebuilt (i : ℕ) (lt : i < 64) :
    folds (List.ofFn (challenges last)) (three aux inst data beta eta p x y z).weight i =
      finalWeights aux inst data beta eta p x y z last i := by
  unfold finalWeights
  rw [← reconstruction _ _ _ _ _ _ _ _ List.length_ofFn List.length_ofFn
    List.length_ofFn List.length_ofFn i lt]
  unfold sequential
  rw [three,step,two,step,one,step]
  rfl

theorem length (k : ℕ) (msg : Fin k → WhirPublicRounds.Poly) (out : Record k) (s : State K) :
    (advance k msg out s).size = s.size / 2^k := by
  induction k generalizing s with
  | zero => simp [advance]
  | succ k ih =>
    rw [advance,ih,pow_succ',← Nat.div_div_eq_div_mul]
    rfl

theorem shifted {b k d t : ℕ} (edge : Edge S R q b k d t g) (s : State K)
    (st : Stage k) (o : Output k) (resp : Fin (2^b) → K) :
    ((shift q edge s st o resp).next o.reply.gamma).size = s.size / 2^k :=
  length k st.checks o.trace s

theorem size : (three aux inst data beta eta p x y z).size = 2^1*64 := by
  rw [three,shifted,two,shifted,one,shifted]
  change (2^15 : ℕ) / 2^2 / 2^3 / 2^3 = 2^1*64
  decide

end
end FormalProof4FHE.HasteBoots.WhirHonestWeights
