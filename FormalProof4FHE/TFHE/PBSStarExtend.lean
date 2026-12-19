module
public import FormalProof4FHE.TFHE.PBSStarWitness
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ}
def prepend (x : RightMask) (m : MasksIn n) : MasksIn (n+1) := Fin.cons x m

theorem zero_at (a b : Fin (n+1)) (ha : a ≠ 0) (hb : b ≠ 0)
    (r : Fin 7) (u : Suffix → Fin 4) : perturb a b r u 0 = (0 : RightMask) := by
  refine Prod.ext rfl ?_
  funext i
  change ((corners a b r (u i) 0 : ℤ):Word) = 0
  generalize u i = z
  fin_cases z <;> simp [corners,deltaAt,Ne.symm ha,Ne.symm hb]

theorem prepended (x : RightMask) (m : MasksIn n) (w : MasksIn (n+1)) (hw : w 0 = 0) :
    prepend x (m + fun i => w i.succ) = prepend x m + w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prepend,hw]
  simp [prepend]

variable (x : RightMask) (s : Finset (Edge (n+1)))

theorem decay (hs : sorted s) (h : touches s) (r : Fin 7) :
    (𝔼 m, flag (vanishes s (r.val+1) (prepend x m))) ≤
      (𝔼 m, flag (vanishes s r.val (prepend x m))) * (3/4)^394 := by
  obtain ⟨a,b,ha,hb,hv⟩ := Star.witness s hs h
  have he (u) : (𝔼 m, flag (vanishes s (r.val+1) (prepend x m + perturb a b r u))) =
      𝔼 m, flag (vanishes s (r.val+1) (prepend x m)) :=
    Fintype.expect_equiv (Equiv.addRight (fun i : Fin n => perturb a b r u i.succ)) _ _ fun m => by
      rw [Equiv.coe_addRight,prepended _ _ _ (zero_at _ _ ha hb _ _)]
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun m _ => level s a b r (prepend x m) (hv r))
  rw [Finset.expect_comm,← Finset.expect_mul] at ht
  simpa only [he,Fintype.expect_const] using ht

theorem all_levels (hs : sorted s) (h : touches s) (k : ℕ) (hk : k ≤ 7) :
    (𝔼 m, flag (vanishes s k (prepend x m))) ≤ ((3/4)^394)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Finset.expect_le Finset.univ_nonempty
    intro m _
    unfold flag
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ ((3/4:ℝ)^394) k]
    exact (Star.decay x s hs h ⟨k,hk⟩).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

set_option exponentiation.threshold 4096 in
theorem one_relation (hs : sorted s) (h : touches s) :
    (𝔼 m, flag (vanishes s 7 (prepend x m))) ≤ 1/2^1144 := by
  refine (Star.all_levels x s hs h 7 le_rfl).trans ?_
  norm_num

end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
