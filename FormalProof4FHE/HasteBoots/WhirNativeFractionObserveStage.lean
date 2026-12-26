module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveOpen

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveStage
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open NativeRootMessage (Digest)
open WhirSharedSumcheck (State)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirHonestExecute (generate)
open WhirOodBinding (Edge)
open WhirJointQueries (Nonce)

theorem option {f : World → Option A} {g : World → A → Option B}
    (hf : Stable f) (hg : ∀ a, Stable (fun w => g w a)) :
    Stable (fun w => (f w).bind (g w)) := by
  refine hf.bind (g := fun q w => q.bind (g w)) ?_
  rintro (_|a)
  · exact constant _
  · exact hg a

theorem answered (p : Program A) : Stable (answer p) := program _

theorem execute (pr : Digest) (round fuel k : ℕ) (s : State K) (j : ℕ) (pre : Input) :
    Stable (fun w => generate w pr round fuel k s j pre) := by
  induction k generalizing s j pre with
  | zero => exact constant _
  | succ k ih =>
    simp only [WhirHonestExecute.generate]
    apply option (answered _)
    intro x
    apply option (ih _ _ _)
    intro y
    exact constant _

open WhirOodBinding (pointTag)
open WhirProofLoop (post)
open WhirProofRounds (Message draw key afterPoint)
open WhirForkExecution (scalar)
open WhirSharedSumcheck (gammaTag)
open WhirClaimWords (encode)

theorem stage {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (round fuel : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : World → (ℕ → K) → Digest) (nonce : Nonce)
    (fix : ∀ x, Stable (fun w => root w x)) :
    Stable (fun w => WhirHonestStage.generate edge w round fuel s a pre (root w) nonce) := by
  unfold WhirHonestStage.generate
  apply option (execute _ _ _ _ _ _ _)
  intro checks
  let src := WhirSharedSumcheck.folds (List.ofFn (WhirProofLoop.challenges checks.2)) a
  refine Stable.bind (fix src) (g := fun digest w =>
      let start := post k checks.2 pre
      (answer (scalar edge.profile fuel pointTag (key round ⟨digest,0,nonce⟩ start)) w).bind fun z =>
      let msg : Message := ⟨digest,encode (WhirCosetEvaluation.value d src z.2) (fun _ => false),nonce⟩
      (answer (draw (afterPoint edge.profile round msg z.1) nonce g b t) w).bind fun qs =>
      (answer (scalar edge.profile fuel gammaTag qs.post.input) w).bind fun x =>
        some (⟨⟨checks.1,msg⟩,⟨checks.2,z.2,qs,x.2,x.1⟩⟩ : WhirHonestStage.Result k)) ?_
  intro digest
  dsimp only
  apply option (answered _)
  intro z
  apply option (answered _)
  intro queries
  apply option (answered _)
  intro x
  exact constant _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveStage
