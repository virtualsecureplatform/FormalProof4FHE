module
public import FormalProof4FHE.HasteBoots.WhirDynamicGame
public import FormalProof4FHE.HasteBoots.WhirDynamicSingle

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicJoint
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)
open WhirDynamicGame
open WhirDynamicBinding (matchesPair delivered)

open WhirDynamicFiber (iid fiber)
open WhirDynamicVisible (early)
variable (t : Trusted) (c : Context) {n : ℕ} (g : Game n) (d : Registry n)

def event (i : Fin n) (W : ℕ) : Set (Realization n) :=
  {z | before t c (z i) W (project t c i z g d) W}

theorem one (i : Fin n) (W : ℕ) (hi : W ≤ 2^128) :
    iid WhirDynamicScript.dist n (event t c g d i W) ≤
      ((W+3 : ℕ) : ENNReal) / 2^128 := by
  have m : Measurable (fun z : Realization n => z i) := measurable_pi_apply _
  have h : MeasurableSet (event t c g d i W) :=
    branch (f := fun z : Realization n => (z i).1) (fun r => m.fst (measurableSet_singleton r))
      (fun s z => before t c (s,(z i).2) W (project t c i z g d) W)
      fun s => (early m.snd s t c W (family t c i g d) W).1
  apply fiber _ i _ h
  intro z
  refine (measure_mono ?_).trans (WhirDynamicSingle.allowance t c W W
    (project t c i z g d) hi)
  intro u hit
  simp only [event,Set.mem_ofPred_eq,independent,Function.update_self] at hit
  exact hit

def reserve (limit : Fin n → ℕ) := ∑ i, (limit i + 3)

theorem joint (limit : Fin n → ℕ) (hi : ∀ i, limit i ≤ 2^128) :
    iid WhirDynamicScript.dist n (⋃ i, event t c g d i (limit i)) ≤
      (reserve limit : ENNReal) / 2^128 := by
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => one t c g d i (limit i) (hi i))).trans ?_)
  rw [reserve,Nat.cast_sum,ENNReal.sum_div]

end
end FormalProof4FHE.HasteBoots.WhirDynamicJoint
