module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltShuffle

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltVisible
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

open WhirNativeFractionSaltOrder (order complete)
open WhirNativeFractionSaltShuffle (stream sequence route streamEq reorder)
open WhirConcreteV13ClassicalPartition (sessions)

theorem trace : Seen (fun x => order fit x free g) := by
  have src := (sessions fit).measurable
  induction g generalizing free with
  | done => exact WhirMultiObserve.constant _
  | external q k ih =>
    exact WhirMultiObserve.bind (f := fun x : Raw n => q.read x.2)
      (fun r => measurable_snd (q.seen r))
      (g := fun r x => order fit x free (k r)) (fun r => ih r free)
  | probe i s q k ih =>
    have m : Measurable (fun x : Raw n => (session fit x i).2 s) :=
      (measurable_pi_apply s).comp (((measurable_pi_apply i).comp src).snd)
    exact WhirMultiObserve.bind (f := fun x => q.read ((session fit x i).2 s))
      (fun r => m (q.seen r)) (g := fun r x => order fit x free (k r)) (fun r => ih r free)
  | reveal i q k ih =>
    by_cases h : free i
    · simp only [order,ite_eq_left h]
      exact WhirMultiObserve.constant _
    · simp only [order,ite_eq_right h]
      exact WhirMultiObserve.bind (f := fun x => q.read (session fit x i))
        (fun r => ((measurable_pi_apply i).comp src) (q.seen r))
        (g := fun r x => order fit x free (k r)) (fun r => ih r free)
  | activate i h k ih =>
    by_cases use : free i
    · simp only [order,ite_eq_left use]
      exact WhirMultiObserve.map (ih _) (List.cons i)
    · simp only [order,ite_eq_right use]
      exact ih free

variable (a : Fin n → Salt)

theorem forArray : Seen (fun w => stream fit g w a) := by
  have m : Measurable (fun w : World => (a,w)) := measurable_const.prodMk measurable_id
  have serial := WhirMultiObserve.map (f := fun w => order fit (a,w) (fun _ => True) g)
    (fun r => m (trace fit (fun _ => True) g r)) (fun l => (complete l).map a)
  intro b
  have eq : {w | stream fit g w a = b} = {w | sequence fit (a,w) g = List.ofFn b} := by
    ext w
    simp only [Set.mem_ofPred_eq,← streamEq,List.ofFn_injective.eq_iff]
  rw [eq]
  exact serial _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltVisible
