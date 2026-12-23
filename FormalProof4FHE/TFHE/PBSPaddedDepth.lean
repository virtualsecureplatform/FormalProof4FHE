module
public import FormalProof4FHE.TFHE.PBSPaddedCones
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (n : ℕ) (os : List Op) (o : Op)

/-- Cost of unfolding the tree of a single register. Identical
subtrees can be counted several times in this upper bound. -/
def spaceFor (i : ℕ) := 2^Layer.depth os i - 1
def need : List ℕ → ℕ
  | [] => 0
  | j::js => spaceFor os j + need js

def skipped (js : List ℕ) := (js.filter fun j => j != 0).map Nat.pred

theorem one : spaceFor os o.1 + spaceFor os o.2 + 1 ≤ spaceFor (o::os) 0 := by
  unfold spaceFor
  change _ ≤ 2^(max (Layer.depth os o.1) (Layer.depth os o.2)+1)-1
  rw [pow_succ]
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) (le_max_left (Layer.depth os o.1) (Layer.depth os o.2))
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) (le_max_right (Layer.depth os o.1) (Layer.depth os o.2))
  have hp : 0 < 2^Layer.depth os o.1 := by positivity
  have hq : 0 < 2^Layer.depth os o.2 := by positivity
  omega

theorem remainder (js : List ℕ) :
    (if 0 ∈ js then spaceFor (o::os) 0 else 0) + need os (skipped js) ≤ need (o::os) js := by
  induction js with
  | nil => simp [skipped,need]
  | cons i js ih =>
    have hh : need os (skipped js) ≤ need (o::os) js := (Nat.le_add_left _ _).trans ih
    cases i with
    | zero =>
      rw [need,ite_eq_left List.mem_cons_self,show skipped (0::js) = skipped js by simp [skipped]]
      exact Nat.add_le_add le_rfl hh
    | succ j =>
      rw [need,show skipped ((j+1)::js) = j::skipped js by simp [skipped],need,
        show spaceFor (o::os) (j+1) = spaceFor os j by rfl]
      simp only [List.mem_cons,Nat.zero_ne_add_one,false_or]
      omega

theorem slice_bound (js : List ℕ) : (Cone.slice n os js).code.length ≤ need os js := by
  induction os generalizing js with
  | nil => exact Nat.zero_le _
  | cons a ps ih =>
    have hr := remainder ps a js
    have hs := one ps a
    have ht := ih (Cone.demand a js)
    rw [Cone.slice]
    by_cases h : 0 ∈ js
    · rw [ite_eq_left h] at hr ⊢
      have he : need ps (Cone.demand a js) = spaceFor ps a.1 + (spaceFor ps a.2 + need ps (skipped js)) := by
        rw [Cone.demand,ite_eq_left h,need,need]
        rfl
      rw [he] at ht
      unfold Cone.includeGate
      split <;> try simp only [List.length_cons]
      all_goals omega
    rw [ite_eq_right h,zero_add] at hr
    rw [ite_eq_right h]
    have he : Cone.demand a js = skipped js := by simp [Cone.demand,h,skipped]
    rw [he] at ht ⊢
    exact ht.trans hr

theorem tree_size :
    (Cone.distinct n (Cone.schedule n os o)).length ≤ spaceFor (o::os) 0 := by
  refine (Chronology.size _ _).trans ?_
  rw [Cone.schedule,List.length_cons]
  have hh := slice_bound n os [o.1,o.2]
  rw [need,need,need,add_zero] at hh
  exact (Nat.add_le_add hh le_rfl).trans (one os o)

theorem covers {h : ℕ} (hg : ∀ i, Layer.depth os i ≤ h) :
    ancestors n (2^h - 1) os := by
  intro xs a ys he
  subst os
  induction xs with
  | nil =>
    refine (tree_size n ys a).trans ?_
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (hg 0)) _
  | cons p ps ih =>
    exact ih (fun i => hg (i+1))
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
