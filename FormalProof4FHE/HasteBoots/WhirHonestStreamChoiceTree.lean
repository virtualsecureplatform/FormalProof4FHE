module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceStep

@[expose] public section
/-! Reduce any bounded preparation tree to the advantage of one adaptive response. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceTree
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitRequest (check falseClaim forged allPaths)
open WhirHonestStreamSplitPool (failures possible weight)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamSplitBias (selects probability)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamContactBase (fixedRisk)

open WhirHonestStreamChoiceStep (Reply History fiber payoff Step Local partition total)

theorem merge (e : Set World) (x : Input) (off n : ℕ) (s : Reply n → Set World)
    (rate : ENNReal) (k : ℕ) (h : Step e x off n rate)
    (ih : ∀ y, ∃ r, law ((e ∩ fiber x off n y) ∩ s y) ≤
      law ((e ∩ fiber x off n y) ∩ falseClaim r) + k * rate * law (e ∩ fiber x off n y)) :
    ∃ r, law (e ∩ {w | w ∈ s (block w x off n)}) ≤
      law (e ∩ falseClaim r) + ((k+1 : ℕ) : ENNReal) * rate * law e := by
  choose f hf using ih
  obtain ⟨y,hy⟩ := h f
  refine ⟨f y,?_⟩
  rw [WhirHonestStreamChoiceStep.partition]
  refine (Finset.sum_le_sum (fun z _ => hf z)).trans ?_
  rw [Finset.sum_add_distrib,← WhirHonestStreamChoiceStep.partition e x off n
    (fun z => falseClaim (f z)),← Finset.mul_sum,total]
  refine (add_le_add hy le_rfl).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,add_comm (_ * rate * law e),add_assoc]

variable {X : Type} (p : Program X) (route : X → Request)

def win (k : ℕ) : Set World := {w |
  cost p w ≤ k ∧ w ∈ falseClaim (route (value p w))}

theorem zero (k : ℕ) (d : ENNReal) (e : Set World) (h : ∀ w, cost p w > k) :
    ∃ r, law (e ∩ win p route k) ≤ law (e ∩ falseClaim r) + d := by
  refine ⟨route (value p (fun _ => 0)),?_⟩
  have eq : e ∩ win p route k = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun ⟨w,_,m,_⟩ => (h w).not_ge m
  rw [eq,measure_empty]
  exact zero_le

theorem compress (q : ℕ) (rate : ENNReal) (h : Local q rate)
    (k j : ℕ) (e : Set World) (hist : History j e) (cap : j + k ≤ q) :
    ∃ r, law (e ∩ win p route k) ≤ law (e ∩ falseClaim r) + k * rate * law e := by
  induction k generalizing p j e with
  | zero =>
    cases p with
    | pure x => exact ⟨route x,(measure_mono (s := e ∩ win (.pure x) route 0)
        (t := e ∩ falseClaim (route x)) (fun _ m => ⟨m.1,m.2.2⟩)).trans le_self_add⟩
    | start | read | hash =>
      apply zero
      intro w
      rw [cost,run,ObservationReplay.run_bind,List.length_append]
      exact Nat.add_pos_left (by exact Nat.one_pos) _
  | succ k ih =>
    cases p with
    | pure x => exact ⟨route x,(measure_mono (s := e ∩ win (.pure x) route (k+1))
        (t := e ∩ falseClaim (route x)) (fun _ m => ⟨m.1,m.2.2⟩)).trans le_self_add⟩
    | start x t =>
      obtain ⟨r,hr⟩ := ih t j e hist (by omega)
      refine ⟨r,?_⟩
      have eq : win (.start x t) route (k+1) = win t route k := by
        ext w
        simp only [win,Set.mem_ofPred_eq,cost,value,run,ObservationReplay.run_bind,List.length_append]
        rw [Nat.add_comm]
        exact and_congr Nat.succ_le_succ_iff Iff.rfl
      rw [eq]
      exact hr.trans (add_le_add le_rfl (mul_le_mul_left
        (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ k)) _) _))
    | read x off n next =>
      have eq : win (.read x off n next) route (k+1) =
          {w | w ∈ win (next (List.ofFn (block w x off n))) route k} := by
        ext w
        simp only [win,Set.mem_ofPred_eq,cost,value,run,ObservationReplay.run_bind,List.length_append]
        rw [Nat.add_comm]
        exact and_congr Nat.succ_le_succ_iff Iff.rfl
      rw [eq]
      exact merge e x off n (fun y => win (next (List.ofFn y)) route k) rate k
        (h j (by omega) e hist x off n) fun y =>
          ih _ _ _ (.next hist x off n y) (by omega)
    | hash x next =>
      have eq : win (.hash x next) route (k+1) =
          {w | w ∈ win (next (block w x 0 64)) route k} := by
        ext w
        simp only [win,Set.mem_ofPred_eq,cost,value,run,ObservationReplay.run_bind,List.length_append]
        rw [Nat.add_comm]
        exact and_congr Nat.succ_le_succ_iff Iff.rfl
      rw [eq]
      exact merge e x 0 64 (fun y => win (next y) route k) rate k
        (h j (by omega) e hist x 0 64) fun y =>
          ih _ _ _ (.next hist x 0 64 y) (by omega)

theorem bound (q : ℕ) (rate : ENNReal) (h : Local q rate) :
    law {w | cost p w ≤ q ∧ w ∈ forged p route} ≤ 1 / 2^81 + q * rate := by
  obtain ⟨r,hr⟩ := compress p route q rate h q 0 Set.univ .init (by omega)
  rw [Set.univ_inter,Set.univ_inter,measure_univ,mul_one] at hr
  refine (measure_mono ?_).trans (hr.trans (add_le_add (fixedRisk r) le_rfl))
  rintro w ⟨cap,no,hit⟩
  rw [result] at hit
  exact ⟨cap,no,hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceTree
