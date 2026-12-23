module
public import FormalProof4FHE.TFHE.PBSFiberTargets
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample)

theorem query_eq (os : List Op) (o : Op) :
    query (withRing s w.1) t w.2.2 (tree input os o.1) (tree input os o.2) w.2.1 =
    request s t input w os o := by
  rw [request,eval_tree,eval_tree]
  rfl

theorem prior_length (os : List Op) : (prior s t input w os).length = os.length := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [prior,List.length_cons,List.length_cons,ih]

theorem past_mem (os : List Op) (i : ℕ) (c : Cipher)
    (h : c ∈ past (withRing s w.1) t w.2.2 w.2.1 (tree input os i)) :
    c ∈ prior s t input w os := by
  induction os generalizing i with
  | nil => exact (List.not_mem_nil h).elim
  | cons o os ih =>
    rw [prior,List.mem_cons]
    cases i with
    | succ i => exact .inr (ih i h)
    | zero =>
      rw [tree,Shared.Circuit.push,past,query_eq,List.mem_cons,List.mem_append] at h
      exact h.imp_right fun ht => ht.elim (ih _) (ih _)

def plan (os : List Op) (o : Op) : Record :=
  ⟨prior s t input w os, request s t input w os o⟩

def pivot (os : List Op) (o : Op) := Free (plan s t input w os o)

def moved (w : Sample) (d : Direction) (u : Vector) : Sample :=
  (w.1,w.2.1 + Direct.move d u,w.2.2)

theorem wires_fixed (os : List Op) (d : Direction) (u : Vector)
    (h : nullOn (prior s t input w os) d) (i : ℕ) :
    wires s t input os (moved w d u) i = wires s t input os w i := by
  rw [eval_tree,eval_tree]
  exact (preserve (withRing s w.1) t w.2.2 w.2.1 d u (tree input os i)
    fun c hc => h c (past_mem s t input w os i c hc)).1

theorem prior_fixed (os : List Op) (d : Direction) (u : Vector)
    (h : nullOn (prior s t input w os) d) :
    prior s t input (moved w d u) os = prior s t input w os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have ht : nullOn (prior s t input w os) d := fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [prior,prior,ih ht,request,request,wires_fixed s t input w os d u ht,
      wires_fixed s t input w os d u ht]

theorem prior_cons_fixed (os : List Op) (o : Op) (d : Direction) (u : Vector)
    (h : nullOn (prior s t input w os) d) :
    prior s t input (moved w d u) (o::os) = prior s t input w (o::os) := by
  rw [prior,prior,prior_fixed s t input w os d u h,request,request,
    wires_fixed s t input w os d u h,wires_fixed s t input w os d u h]

theorem plan_fixed (os : List Op) (o : Op) (u : Vector) :
    plan s t input (moved w (direction (plan s t input w os o)) u) os o =
      plan s t input w os o := by
  let d := direction (plan s t input w os o)
  have h : nullOn (prior s t input w os) d := (direction_exists (plan s t input w os o)).choose_spec.1
  change plan s t input (moved w d u) os o = plan s t input w os o
  rw [plan,plan,prior_fixed s t input w os d u h,request,request,
    wires_fixed s t input w os d u h,wires_fixed s t input w os d u h]

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
