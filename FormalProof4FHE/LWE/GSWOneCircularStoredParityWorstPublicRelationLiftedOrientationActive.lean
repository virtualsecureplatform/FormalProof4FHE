import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationMove

/-! # A difference can survive only when every selected pair is unequal -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open Tangent.Clique.Direct.Reorder.Block.PairOrder (pin pin_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)
open Prediction
variable {m : ℕ}
local notation "V" => Bits n
local notation "T" => Bits n → Bits n → ℝ

namespace Pairs
variable (p : Pairs n m) (i j : Fin n) (hi : p.Free i) (hj : p.Free j) (hne : i ≠ j)
local notation "nextP" => push p i j hi hj hne

theorem free_push (x : Fin n) (hx : p.Free x) (a : x ≠ i) (b : x ≠ j) : (nextP).Free x := by
  intro l t
  cases l using Fin.cases
  · cases t <;> simp [push,a,b]
  exact hx _ _

theorem slice (s v : V) (u : Bits (m+1) → Bits n)
    (hu : (nextP).Chart s u) (hv : ∀ x, x ≠ i → x ≠ j → v x = s x) (he : v i ≠ v j) :
    p.Chart v (fun a ↦ u (Fin.cons (v i) a)) := by
  constructor
  · intro a l b
    simpa [push] using hu.1 (Fin.cons (v i) a) l.succ b
  intro a x hx
  by_cases xi : x = i
  · subst x
    simpa [push] using hu.1 (Fin.cons (v i) a) 0 false
  by_cases xj : x = j
  · subst x
    have hj' : (!v i) = v j := by cases h₁ : v i <;> cases h₂ : v j <;> simp [h₁,h₂] at he ⊢
    simpa [push,hj'] using hu.1 (Fin.cons (v i) a) 0 true
  exact (hu.2 _ _ (free_push p i j hi hj hne x hx xi xj)).trans (hv x xi xj).symm

theorem advance (h f : T) (hf : p.Controls h f) : (nextP).Controls h (vary f i j) := by
  intro s t ha
  let v := s ∘ Equiv.swap i j
  have hv (x) (a : x ≠ i) (b : x ≠ j) : v x = s x := by
    simp [v,Equiv.swap_apply_of_ne_of_ne a b]
  have hs : s i ≠ s j := by
    intro e
    have he : v = s := funext (Equiv.apply_swap_eq_self e)
    exact ha (sub_eq_zero.mpr (congrArg (fun x ↦ f x t) he))
  have vi : v i = s j := by simp [v]
  have vj : v j = s i := by simp [v]
  constructor
  · intro l
    cases l using Fin.cases with
    | zero => exact hs.symm
    | succ l =>
      change s (p.atBit l true) ≠ s (p.atBit l false)
      by_cases z : f s t = 0
      · have hn : f v t ≠ 0 := fun a ↦ ha (sub_eq_zero.mpr (a.trans z.symm))
        have he (b) := hv (p.atBit l b) (hi l b).symm (hj l b).symm
        rw [← he,← he]
        exact (hf v t hn).1 l
      exact (hf s t z).1 l
  intro u hu
  have bound (w : V) (hw : ∀ x, x ≠ i → x ≠ j → w x = s x) (e : w i ≠ w j) :
      |f w t| ≤ ∑ a : Bits m, |h (u (Fin.cons (w i) a)) t| := by
    by_cases z : f w t = 0
    · rw [z,abs_zero]
      exact Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    exact (hf w t z).2 _ (slice p i j hi hj hne s w u hu hw e)
  refine (abs_sub _ _).trans ((add_le_add (bound v hv (by rw [vi,vj]; exact hs.symm))
    (bound s (fun _ _ _ ↦ rfl) hs)).trans_eq ?_)
  rw [vi,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) ↦ Bool))
    (fun a ↦ |h (u a) t|), Fintype.sum_prod_type,Fintype.sum_bool]
  cases hi' : s i <;> cases hj' : s j <;> simp [hi',hj'] at hs <;> first | rfl | exact add_comm _ _

end Pairs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
