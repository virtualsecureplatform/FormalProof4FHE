module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkMain
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteTail

@[expose] public section
/-! Count the auxiliary verifier on arbitrary submitted wires. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkResponse
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirHonestWorkMain (Trials length zero combine)
open WhirHonestWorkVerifier (log append)
open WhirHonestNonceScope (Separated draw seq blank)
open WhirForkExecution (Check next loop Step gate)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Wire verify)
open WhirHonestParentReplay (respond)
open WhirHonestParentPrice (bound)
open WhirHonestCompleteTail (budget limit)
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

theorem preserve {p : Check A} {f : A → Check B} {n : ℕ} (h : Trials w t p n)
    (rest : ∀ a, Separated (f a)) : Trials w t (next p f) n :=
  combine (m := 0) w t h fun a => zero w t (rest a)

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
    Trials w t (respond pow18 pr pub bound fuel a p) (11 + budget fuel) := by
  unfold respond
  apply following w t (prefixTrials _ _ _ _ _ _ _)
  intro o e
  have h : WhirHonestLoop.Run w (verify pr pub a p fuel) o (log (verify pr pub a p fuel) w) :=
    Prod.ext e rfl
  have ht : Trials w t (WhirHonestCompleteReplay.tail pow18 pr pub fuel a p o) (budget fuel) :=
    length (p := WhirHonestCompleteReplay.tail pow18 pr pub fuel a p o)
      (n := budget fuel) w t (limit w pr pub a p fuel o _ pow18 h)
  exact preserve w t (preserve w t ht (fun _ => blank _)) (fun _ => blank _)

theorem nine : 11 + budget 9 = 10870 := by rw [WhirHonestCompleteTail.formula]

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkResponse
