module
public import FormalProof4FHE.HasteBoots.WhirDynamicJoint
public import FormalProof4FHE.HasteBoots.WhirDynamicCharge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicTrace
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
open WhirDynamicCharge (price fault alarm immediate propagate)
open WhirDynamicFiber (iid)
open WhirDynamicJoint (reserve event joint)

variable (t : Trusted) (c : Context) {n : ℕ} (z : Realization n)

def debit (i : Fin n) (k : ℕ) (bill : Fin n → ℕ) : Fin n → ℕ :=
  fun l => if i = l then k + bill l else bill l

theorem total (i : Fin n) (k : ℕ) (bill : Fin n → ℕ) :
    ∑ l, debit i k bill l = k + ∑ l, bill l := by
  have eq : debit i k bill = fun l => (if i = l then k else 0) + bill l := by
    funext l
    by_cases h : i = l <;> simp [debit,h]
  rw [eq,Finset.sum_add_distrib]
  simp

/-- A prefix of the actual execution ending at any soundness or delivery
failure. The ledger includes work at all intervening registrations. -/
inductive Failure : Game n → Registry n → (Fin n → ℕ) → Prop where
  | here {i : Fin n} {op : Op} {f : Reply → Game n} {d : Registry n}
      (bad : fault t c (z i) (d i) op) :
      Failure (.step i op f) d (debit i (price t c (z i) (d i) op) 0)
  | later {i : Fin n} {op : Op} {f : Reply → Game n} {d : Registry n} {bill : Fin n → ℕ}
      (tail : let r := decideReply t c (z i) (d i) op
              Failure (f r) (Function.update d i (advance (d i) op r)) bill) :
      Failure (.step i op f) d (debit i (price t c (z i) (d i) op) bill)

theorem detect {g : Game n} {d : Registry n} {bill : Fin n → ℕ}
    (h : Failure t c z g d bill) :
    ∃ i, alarm t c (z i) (d i) (project t c i z g d) (bill i) := by
  induction h with
  | @here i op f d bad =>
    refine ⟨i,?_⟩
    simp only [project,ite_true,debit,Pi.zero_apply,Nat.add_zero]
    exact immediate _ _ _ _ _ _ bad
  | @later i op f d bill _ ih =>
    obtain ⟨l,hit⟩ := ih
    refine ⟨l,?_⟩
    by_cases e : i = l
    · subst l
      simp only [project,debit,ite_true]
      simp only [Function.update_self] at hit
      exact propagate _ _ _ _ _ _ _ hit
    · simp only [project,debit,ite_eq_right e]
      simp only [Function.update_of_ne (Ne.symm e)] at hit
      exact hit

def bad (g : Game n) (limit : Fin n → ℕ) : Set (Realization n) :=
  {w | ∃ bill, Failure t c w g (fun _ => none) bill ∧ bill ≤ limit}

theorem unified (g : Game n) (limit : Fin n → ℕ) (hi : ∀ i, limit i ≤ 2^128) :
    iid WhirDynamicScript.dist n (bad t c g limit) ≤ (reserve limit : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (joint t c g (fun _ => none) limit hi)
  rintro w ⟨bill,hit,le⟩
  obtain ⟨i,h⟩ := detect t c w hit
  exact Set.mem_iUnion.mpr ⟨i,h _ _ (le i) (le i)⟩

end
end FormalProof4FHE.HasteBoots.WhirDynamicTrace
