module
public import FormalProof4FHE.HasteBoots.WhirPooledLedger

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledVisible
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (packet decoder outage)
open WhirDynamicBinding (matchesPair)
open WhirDynamicCharge (price fault)
open WhirDynamicTrace (debit Failure)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiFeedback (check)
open WhirMultiInteraction (view)
open WhirMultiObserve (Seen branch)
open WhirMultiComplete (Job)
open WhirMultiRegistration (Public)
open WhirHonestStreamEightyPublic (correct)
open OracleProgram (Program)
open WhirPooledLedger (bill alert fee problem admission)
open scoped Classical
noncomputable section

open WhirDynamicVisible (read)
open WhirDynamicGame (observed)

variable (t : Trusted) (c : Context) {n : ℕ} (i : Fin n)

theorem spent (e : Entry) (op : Op) :
    Seen (fun z : Realization n => fee t c (z i) e op) := by
  have m : Measurable (fun z : Realization n => z i) := measurable_pi_apply _
  unfold fee
  cases op with
  | register => rcases e with _|⟨j,s,p⟩ <;> simp only [price,admission] <;> exact WhirMultiObserve.constant _
  | query s tag p =>
    exact WhirMultiObserve.map (read ((measurable_pi_apply s).comp m.snd) tag p)
      (fun r => r.2 + 1 + admission e (.query s tag p))
  | submit a =>
    rcases e with _|⟨j,s,p⟩
    · exact WhirMultiObserve.constant _
    simp only [price]
    by_cases ok : matchesPair t j a
    · simp only [ite_eq_left ok]
      let v := decoder t c j p
      exact WhirMultiObserve.map (read ((measurable_pi_apply s).comp m.snd) true
        (check v.profile v.parse a)) (fun r => r.2 + 1 + 0)
    · simp only [ite_eq_right ok]
      exact WhirMultiObserve.constant _

theorem point (e : Entry) (op : Op) :
    MeasurableSet {z : Realization n | problem t c (z i) e op} := by
  have m : Measurable (fun z : Realization n => z i) := measurable_pi_apply _
  rcases e with _|⟨j,s,p⟩ <;> cases op <;> simp only [problem,fault] <;> try exact MeasurableSet.empty
  · rename_i j plan
    refine branch (f := fun z : Realization n => (z i).1)
      (fun s => m.fst (measurableSet_singleton s))
      (fun s z => let p := packet t c j ((z i).2 s).1
                  outage t c j p.1 (plan s p) ((z i).2 s).2) ?_
    intro s
    have ms := (measurable_pi_apply s).comp m.snd
    refine branch (f := fun z : Realization n => packet t c j ((z i).2 s).1)
      (fun p => ms.fst (WhirDynamicLocal.visible t c j p))
      (fun p z => outage t c j p.1 (plan s p) ((z i).2 s).2) ?_
    intro p
    by_cases ok : WhirMultiNative.good t j.x j.y p.1
    · simp only [outage,ok,not_true_eq_false,false_or]
      exact ms.snd (measurableSet_toMeasurable law _)
    · simp [outage,ok]
  · rename_i a
    by_cases h : matchesPair t j a ∧ correct a.table
    · simp [h]
    · simp only [h,not_false_eq_true,and_true]
      exact observed t c i (some (j,s,p)) (.submit a) (bit true)

theorem visible (g : Game n) (d : Registry n) (W : ℕ) :
    Seen (fun z => bill t c z g d W i) ∧
    MeasurableSet {z | alert t c z i g d W} := by
  induction g generalizing d W with
  | stop => exact ⟨WhirMultiObserve.constant _,MeasurableSet.empty⟩
  | step l op f ih =>
    have m := WhirMultiObserve.pair (observed t c l (d l) op) (spent t c l (d l) op)
    let rest := fun (r : Reply) => Function.update d l (advance (d l) op r)
    constructor
    · refine WhirMultiObserve.bind m (g := fun x z =>
        debit l (min W x.2) (bill t c z (f x.1) (rest x.1) (W-x.2)) i) ?_
      intro x
      exact WhirMultiObserve.map (ih x.1 (rest x.1) (W-x.2)).1
        (fun b => if l = i then min W x.2 + b else b)
    · refine branch m (fun x z => x.2 ≤ W ∧ ((l = i ∧ problem t c (z l) (d l) op) ∨
        alert t c z i (f x.1) (rest x.1) (W-x.2))) ?_
      intro x
      by_cases h : x.2 ≤ W
      · by_cases eq : l = i
        · simp only [h,eq,true_and]
          subst l
          exact (point t c i (d i) op).union (ih x.1 (rest x.1) (W-x.2)).2
        · simp only [h,eq,false_and,false_or,true_and]
          exact (ih x.1 (rest x.1) (W-x.2)).2
      · simp [h]

theorem measurable (g : Game n) (d : Registry n) (W : ℕ) :
    Measurable (fun z => bill t c z g d W i) :=
  measurable_to_countable fun z => (visible t c i g d W).1 (bill t c z g d W i)

end
end FormalProof4FHE.HasteBoots.WhirPooledVisible
