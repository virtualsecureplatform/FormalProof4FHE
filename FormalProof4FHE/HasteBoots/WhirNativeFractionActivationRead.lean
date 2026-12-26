module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGuard

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationRead
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirDynamicScript (Salt Slot Bank Reply coins banks dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean)
open scoped Classical
noncomputable section

variable {n : ℕ}

open WhirNativeFractionActivationGame (Schedule Outcome Hazard View assess scan alert alarm)
variable (u : World) (z : Realization n) (i : Fin n)

open WhirNativeFractionActivationGuard (safe)
open WhirConcreteV13ClassicalDomain (Raw route Address outside session)
open WhirConcreteV13ClassicalCompiler (answer)
open WhirMultiInteraction (view)
variable (fit : n ≤ 2^64) (msg : Input) (off len : ℕ)

def external : View World where
  read w := WhirDynamicScript.bytes (bytes w msg off len)
  seen := WhirMultiObserve.map (WhirMultiObserve.read msg off len)
    (fun xs => WhirDynamicScript.bytes (List.ofFn xs))

def request (a : Address n) : View Tape where
  read y := (external a.msg off len).read (view y a.online)
  seen := by
    have m : Measurable (fun y : Tape => view y a.online) := by
      unfold view
      split <;> fun_prop
    exact fun r => m ((external a.msg off len).seen r)

def raw (next : Input → Schedule n) :=
  match route fit msg with
  | none => Schedule.external (external msg off len) (next ∘ answer)
  | some a => .probe a.i a.s (request off len a) (next ∘ answer)

variable {free : Fin n → Prop} {w : ℕ} (x : Raw n) (v : World)
local notation "External" => WhirConcreteV13ClassicalDomain.outside fit v (Prod.snd x)
local notation "Slots" => WhirConcreteV13ClassicalDomain.session fit x

theorem proceed (next : Input → Schedule n)
    (ok : safe External Slots free (raw fit msg off len next) (w+1)) :
    safe External Slots free (next (bytes x.2 msg off len)) w := by
  unfold raw at ok
  cases r : route fit msg with
  | none =>
    rw [r] at ok
    rw [← WhirConcreteV13ClassicalDomain.external fit v x.2 msg off len r]
    exact WhirNativeFractionActivationGuard.reduce External Slots
      (g := next (bytes External msg off len)) ok (Nat.le_succ w)
  | some a =>
    rw [r] at ok
    rw [← WhirConcreteV13ClassicalDomain.routed fit r,
      ← WhirConcreteV13ClassicalDomain.stream fit x a off len]
    intro k unused
    have skip := ok k unused
    rw [alert,scan] at skip
    split at skip
    · exact (skip trivial).elim
    · exact skip

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationRead
