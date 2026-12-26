module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkMain
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteTail

@[expose] public section
/-! Count the auxiliary verifier on arbitrary submitted wires. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkResponse
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirHonestWorkMain (Trials length zero combine preserve skip exchange)
open WhirHonestWorkVerifier (log append)
open WhirHonestNonceScope (Separated draw seq blank)
open WhirForkExecution (Check next loop Step gate)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Wire verify)
open WhirHonestParentReplay (respond)
open WhirHonestParentPrice (bound)
open WhirHonestPrepareCost (child)
open WhirGoldFour (K)
noncomputable section

variable {A B : Type} (w : World) (t : ℕ)
theorem following {p : Check A} {f : A → Check B} {n m : ℕ} (h : Trials w t p n)
    (rest : ∀ a, value p w = some a → Trials w t (f a) m) : Trials w t (next p f) (n+m) := by
  unfold Trials next
  rw [append]
  refine (WhirHonestWorkVerifier.add _ _ _).trans (Nat.add_le_add h ?_)
  cases e : value p w with
  | none => exact length w t (NativeBabyBearLookupLogBudget.Entries.pure _ _ _)
  | some a => exact rest a e

theorem round {S R : Type} {q b k d count g : ℕ}
    (edge : WhirOodBinding.Edge S R q b k d count g)
    (r fuel : ℕ) (s : WhirSharedSumcheck.State K) (pre : Input) (st : WhirProofLoop.Stage k)
    (opening : List ℕ → Check Unit) (ok : ∀ js, Separated (opening js)) :
    Trials w t (WhirProofLoop.roundProgram r fuel q edge s pre st opening) 5 := by
  unfold WhirProofLoop.roundProgram
  apply skip w t (WhirHonestWorkOpen.series _ _ _ _ _ _ _ _)
  intro
  apply preserve w t (exchange _ _ _ _ _ _ _ _ _ _)
  exact fun _ => seq (ok _) fun _ => blank _

theorem continuation {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (fuel : ℕ) (inst : WhirSharedPath.Instance) (data : WhirBatchBridge.Data) (beta eta : K)
    (pre : Input) (p : WhirProofLoop.Proof) (tab : WhirGroupSlots.Table) :
    Trials w t (WhirContinuation.program aux fuel inst data beta eta pre p tab) 20 := by
  unfold WhirContinuation.program
  apply combine (m := 15) w t (round w t _ _ _ _ _ _ _ (fun js => WhirHonestWorkOpen.base _ _ _ _ js _))
  intro
  apply combine (m := 10) w t (round w t _ _ _ _ _ _ _ (fun js => WhirHonestWorkOpen.auth _ _ _ _ js _))
  intro
  apply combine (m := 5) w t (round w t _ _ _ _ _ _ _ (fun js => WhirHonestWorkOpen.auth _ _ _ _ js _))
  intro
  apply skip w t (WhirHonestWorkOpen.series _ _ _ _ _ _ _ _)
  intro
  apply preserve w t
  · unfold WhirProofRounds.finish
    apply preserve w t (length w t (WhirHonestCompleteRound.draws _ _ _ _ _ _))
    intro
    refine seq (WhirHonestWorkOpen.auth _ _ _ _ _ _) fun _ => seq (WhirHonestWorkTree.loop _ ?_)
      fun _ => WhirHonestWorkTree.gate (blank _)
    intro
    unfold WhirProofRounds.compareAll
    split
    · exact WhirHonestWorkTree.gate (blank _)
    · exact blank _
  · exact fun _ => blank _

variable {n m k : ℕ} [NeZero k] (pr : Digest) (fuel : ℕ)

theorem series (tag : Input) (l : ℕ) (steps : Fin l → Step) (pre : Input) (c : K) :
    Separated (loop pr fuel tag l steps pre c) := by
  induction l generalizing pre c with
  | zero => exact blank _
  | succ l ih =>
    rw [loop]
    unfold WhirForkExecution.guard
    split
    · exact seq (draw _ _ _ _) fun _ => seq (ih _ _ _) fun _ => blank _
    · exact blank _

variable (pub : WhirForkPath.Public n m k) (a : WhirAuxFork.Parent) (p : Wire k)

theorem prefixTrials : Trials w t (verify pr pub a p fuel) 11 := by
  unfold verify
  apply combine (m := 4) w t (length w t (child _ _ _))
  intro
  apply combine (m := 4) w t (zero w t (draw _ _ _ _))
  intro
  apply combine (n := 0) (m := 4) w t
  · apply zero
    unfold gate
    refine seq (series _ _ _ _ _ _ _) fun _ => seq (draw _ _ _ _) fun _ => ?_
    unfold WhirForkExecution.guard
    split
    · exact seq (series _ _ _ _ _ _ _) fun _ => blank _
    · exact blank _
  intro
  apply combine (m := 4) w t (zero w t (draw _ _ _ _))
  intro
  apply combine (m := 4) w t (zero w t (draw _ _ _ _))
  intro
  apply combine (m := 0) w t (length w t (WhirHonestPrepareCost.bound _ _ _ _))
  intro
  exact zero w t (seq (draw _ _ _ _) fun _ => blank _)

theorem total (pow18 : Bool) :
    Trials w t (respond pow18 pr pub bound fuel a p) 31 := by
  unfold respond
  apply combine (m := 20) w t (prefixTrials _ _ _ _ _ _ _)
  intro
  apply preserve w t
  · apply preserve w t
    · exact continuation _ _ _ _ _ _ _ _ _ _ _
    · exact fun _ => blank _
  · exact fun _ => blank _

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkResponse
