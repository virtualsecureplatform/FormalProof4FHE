module
public import FormalProof4FHE.TFHE.PBSCrossShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

variable {n : ℕ} (s : Finset (Edge n))

theorem level (a b : Fin n) (r : Fin 7) (m : MasksIn n)
    (h : ∀ v : Column n, ∃ z, relation s r (v + corners a b r z) ≠ 0) :
    (𝔼 u, flag (vanishes s (r.val+1) (m + perturb a b r u))) ≤
      flag (vanishes s r.val m) * (3/4)^394 := by
  by_cases hm : vanishes s r.val m
  · rw [flag_true hm,one_mul]
    let P := fun (i : Suffix) (z : Fin 4) => relation s r (col m i + corners a b r z) = 0
    have hp := product_flag P (3/4) fun i => three _ (h _)
    rw [Fintype.card_fin] at hp
    refine le_trans ?_ hp
    apply Finset.expect_le_expect
    intro u _
    refine monoFlag fun hu i => ?_
    exact (rel_add s a b r r u m i).symm.trans (hu r (by omega) i)
  rw [flag_false hm,zero_mul]
  apply Finset.expect_le Finset.univ_nonempty
  intro u _
  exact le_of_eq (flag_false fun hu => hm ((old_iff s a b r u m).mp
    (fun j hj => hu j (by omega))))

theorem decay (hs : sorted s) (h : s.Nonempty) (r : Fin 7) :
    (𝔼 m, flag (vanishes s (r.val+1) m)) ≤
      (𝔼 m, flag (vanishes s r.val m)) * (3/4)^394 := by
  obtain ⟨a,b,ha⟩ := witness s hs h
  have he (u) : (𝔼 m, flag (vanishes s (r.val+1) (m + perturb a b r u))) =
      𝔼 m, flag (vanishes s (r.val+1) m) :=
    Fintype.expect_equiv (Equiv.addRight (perturb a b r u)) _ _ fun _ => rfl
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun m _ => level s a b r m (ha r))
  rw [Finset.expect_comm,← Finset.expect_mul] at ht
  simpa only [he,Fintype.expect_const] using ht

theorem all_levels (hs : sorted s) (h : s.Nonempty) (k : ℕ) (hk : k ≤ 7) :
    (𝔼 m, flag (vanishes s k m)) ≤ ((3/4)^394)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Finset.expect_le Finset.univ_nonempty
    intro m _
    unfold flag
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ ((3/4:ℝ)^394) k]
    exact (decay s hs h ⟨k,hk⟩).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

set_option exponentiation.threshold 4096 in
theorem one_relation (hs : sorted s) (h : s.Nonempty) :
    (𝔼 m, flag (vanishes s 7 m)) ≤ 1/2^1144 := by
  refine (all_levels s hs h 7 le_rfl).trans ?_
  norm_num

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
