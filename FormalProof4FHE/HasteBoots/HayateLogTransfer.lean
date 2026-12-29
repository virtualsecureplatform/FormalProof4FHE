module
public import FormalProof4FHE.HasteBoots.HayateConsistency
public import FormalProof4FHE.HasteBoots.HayateTwoOracles

@[expose] public section
/-!
# Returning to independent random functions

The output determines the hash log. All other checks can depend
on the challenge table and the visible output, including the
claimed hash answers. A decision made using further hash calls
has to include those calls and answers in the experiment.
-/
namespace FormalProof4FHE.HasteBoots.HayateLogTransfer

open NativeRootMessage (Digest)
open HayateSide (Memory Visible Space)
open HayateWave (Wave mass cut)
open HayateAverage (mean)
open HayateConsistency (Log seen agrees overhead)
open HayatePurification (Hash wrap)
open HayateTwoOracles (Program)
open Quantum Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

variable {X V D Y B : Type} [Fintype X] [DecidableEq X]

theorem entry (L : Log X) (cap : (loggedCells L).card ≤ 2^65) (ok : Prop)
    (v : Hash X → Wave V) (x : V) :
    (mean fun h => if ok ∧ agrees L h then ‖v h x‖^2 else 0) ≤
      (∑ d : Memory X, if ok ∧ seen L d then ‖wrap v (x,d)‖^2 else 0) +
      overhead * mass (fun d => wrap v (x,d)) := by
  by_cases pass : ok
  · simp only [pass,true_and]
    rw [HayateConsistency.true_mass L (fun h => v h x)]
    have bound := HayateConsistency.compared L cap (fun d => wrap v (x,d))
    rw [HayateWave.weight] at bound
    exact bound
  simp only [pass,false_and,ite_false,HayateAverage.const,sum_const_zero,zero_add]
  exact mul_nonneg (by unfold overhead; positivity) (HayateWave.nonneg _)

theorem columns [Fintype V] (L : V → Log X) (cap : ∀ x, (loggedCells (L x)).card ≤ 2^65)
    (ok : V → Prop) (v : Hash X → Wave V) (norm : mass (wrap v) ≤ 1) :
    (mean fun h => mass (cut (fun x => ok x ∧ agrees (L x) h) (v h))) ≤
      mass (cut (fun z => ok z.1 ∧ seen (L z.1) z.2) (wrap v)) + overhead := by
  have all := sum_le_sum (s := univ) (fun x _ => entry (L x) (cap x) (ok x) v x)
  rw [HayateAverage.sum_mean (fun x h => if ok x ∧ agrees (L x) h then ‖v h x‖^2 else 0),
    sum_add_distrib,← mul_sum] at all
  have weights {I : Type} [Fintype I] (l r : I → Prop) (w : Wave I) :
      mass (cut (fun i => l i ∧ r i) w) = ∑ i, if l i ∧ r i then ‖w i‖^2 else 0 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : l i ∧ r i <;> simp [cut,h]
  simp_rw [weights]
  rw [Fintype.sum_prod_type]
  refine all.trans (add_le_add le_rfl (mul_le_of_le_one_right (by unfold overhead; positivity) ?_))
  rwa [mass,Fintype.sum_prod_type] at norm

structure Transcript (D Y X V : Type) [DecidableEq X] where
  log : (D → Y) → V → Log X
  check : (D → Y) → V → Prop
  cap : ∀ f x, (loggedCells (log f x)).card ≤ 2^65

namespace Transcript

variable (r : Transcript D Y X V)

def actual (f : D → Y) (h : Hash X) (v : V) := r.check f v ∧ agrees (r.log f v) h

def simulated (f : D → Y) (z : V × Memory X) := r.check f z.1 ∧ seen (r.log f z.1) z.2

end Transcript

variable [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y] [Fintype B] [DecidableEq B]
    (a : Program D Y X B) (q : ℕ)

def chance (event : (D → Y) → Hash X → Visible X B → Prop) :=
  mean fun f => mean fun h => mass (cut (event f h) (a.run f h q))

def observed (event : (D → Y) → Space X B → Prop) :=
  HayateFinding.probability (a.joint q) q event

omit [Nonempty Y] in
theorem mono {u v : (D → Y) → Hash X → Visible X B → Prop}
    (h : ∀ f g i, u f g i → v f g i) : chance a q u ≤ chance a q v :=
  HayateAverage.mono fun f => HayateAverage.mono fun g => HayateWave.mono (h f g) _

theorem transfer (r : Transcript D Y X (Visible X B)) :
    chance a q r.actual ≤ observed a q r.simulated + overhead := by
  let f := fun g => mass (cut (r.simulated g) ((a.joint q).run g q))
  change _ ≤ mean f + overhead
  rw [← HayateAverage.const (Y := D → Y) overhead,← HayateAverage.add]
  apply HayateAverage.mono
  intro g
  unfold f
  rw [a.simulated]
  exact columns (r.log g) (r.cap g) (r.check g) (fun h => a.run g h q) (a.unit_mass g q)

end
end FormalProof4FHE.HasteBoots.HayateLogTransfer
