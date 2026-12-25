module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationIssue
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

open WhirHonestNativePublic (Trusted)
open WhirConcreteV13Protocol (Pair Pads job plan selector register)
open WhirConcreteV13Profile (config)
open WhirNativeFractionVerifyJoint (IssuedFor joint)

variable (t : Trusted) (a : Pads) (p : Pair)

def ready (s : Salt) (y : Tape) :=
  IssuedFor t config (job a p) (plan a s) (WhirDynamicLocal.packet t config (job a p) y.1) y.2

def preparation : Hazard where
  failed s := toMeasurable (law.prod law) {y | ¬ ready t a p s y}
  visible _ := measurableSet_toMeasurable _ _
  rate s := by
    rw [measure_toMeasurable]
    refine (measure_mono ?_).trans (joint t config (job a p) (plan a s))
    intro y fail
    exact ⟨Nat.zero_le _,fail⟩

theorem delivered (x : Slot) (h : ¬ (assess (preparation t a p) x).alarm) :
    ready t a p x.1 (x.2 x.1) := by
  by_contra bad
  have incl : x.2 x.1 ∈ (preparation t a p).failed x.1 :=
    subset_toMeasurable _ _ bad
  rw [assess,ite_eq_left incl] at h
  exact h trivial

def issuance : View Slot where
  read x := WhirDynamicScript.issued x.1 (register t a p x)
  seen := by
    have salt : Seen (fun x : Slot => x.1) :=
      fun s => measurable_fst (measurableSet_singleton s)
    refine WhirMultiObserve.bind salt
      (g := fun s x => WhirDynamicScript.issued s
        (WhirDynamicLocal.packet t config (job a p) (x.2 s).1)) ?_
    intro s
    have m : Measurable (fun x : Slot => (x.2 s).1) := by fun_prop
    exact WhirMultiObserve.map
      (f := fun x : Slot => WhirDynamicLocal.packet t config (job a p) (x.2 s).1)
      (fun r => m (WhirDynamicLocal.visible t config (job a p) r))
      (WhirDynamicScript.issued s)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationIssue
