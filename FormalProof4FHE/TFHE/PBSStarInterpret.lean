module
public import FormalProof4FHE.TFHE.PBSStarProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
theorem earliest (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
    (w : Sample) (os : List Op) (j : ℕ) (hj : os.length = j+1) :
    wires s t input os w j = wires s t input [anchor os] w 0 := by
  induction os generalizing j with
  | nil => simp at hj
  | cons o os ih =>
    rw [List.length_cons] at hj
    rw [anchor]
    split
    next h =>
      subst os
      have : j = 0 := by simpa using hj.symm
      subst j
      rfl
    next h =>
      have hp := List.length_pos_of_ne_nil h
      cases j with
      | zero => omega
      | succ j => exact ih j (by omega)

variable {n : ℕ} (b : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (m : MasksIn (n+1)) (e : Fin (n+1) → Word) (w : Sample) (x : Cipher)

def represents (os : List Op) :=
  os ≠ [] → wires (secret k) t (Circuit.inputs b k (m,e)) [anchor os] w 0 = x

theorem get_node (os : List Op) (h : represents b k t m e w x os) (j : ℕ)
    (hj : os.length ≤ j+1) :
    wires (secret k) t (Circuit.inputs b k (m,e)) os w j =
      vertex (secret k) b e x m (node n os j) := by
  rw [node]
  split
  next h₀ =>
    rw [eval_tree,raw_input _ _ _ h₀,run,vertex,Fin.cons_succ]
    rfl
  next h₀ =>
    rw [earliest _ _ _ _ _ _ (by omega),vertex,Fin.cons_zero]
    exact h (fun he => h₀ (he ▸ Nat.zero_le _))

theorem present (os : List Op) (h : represents b k t m e w x os)
    (hs : shape os) :
    prior (secret k) t (Circuit.inputs b k (m,e)) w os =
      (graph n os).map (pair (secret k) b e x m) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have hm : represents b k t m e w x os := by
      intro hn
      simpa only [anchor,ite_eq_right hn] using h (List.cons_ne_nil _ _)
    rw [prior,graph,List.map_cons,ih hm hs.2.2,request,
      get_node b k t m e w x os hm _ hs.1,get_node b k t m e w x os hm _ hs.2.1]
    rw [names,canon]
    split
    · rfl
    exact congrArg (fun y => y :: _) (swap_query _ _)
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
