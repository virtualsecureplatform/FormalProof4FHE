module
public import FormalProof4FHE.TFHE.PBSHybridUnary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers)

variable (p : Cipher → Cipher → ℝ) (hp : ∀ a b, 0 ≤ p a b)
include hp

theorem recent (os : List Op) (o : Op) (i : ℕ) :
    weight t d k v f (o::os) (fun g => p (g 0) (g (i+1))) ≤
      factor^2 * 𝔼 z, 𝔼 y, p (ciphertext t k z) (represent t k f os i y) := by
  rw [weight]
  refine (monotone t d k v f os fun g => lift t d k (logic v os) g o
    (fun r => p (r 0) (r (i+1))) (fun _ => hp _ _)).trans ?_
  change weight t d k v f os (fun g => factor * 𝔼 z, p (ciphertext t k z) (g i)) ≤ _
  rw [scale,expect _ _ _ _ _ _ (fun z g => p (ciphertext t k z) (g i)),sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [factor])
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun z _ => unary t d k v f os _ (hp (ciphertext t k z)) i

theorem distinct (os : List Op) (i j : ℕ) (hne : i ≠ j) :
    weight t d k v f os (fun g => p (g i) (g j)) ≤
      factor^2 * 𝔼 z, 𝔼 y, p (represent t k f os i z) (represent t k f os j y) := by
  induction os generalizing i j with
  | nil =>
    simp only [weight,represent,List.length_nil,Nat.not_lt_zero,ite_false,Nat.sub_zero,
      Fintype.expect_const]
    exact le_mul_of_one_le_left (hp _ _) (by norm_num [factor])
  | cons o os ih =>
    cases i <;> cases j
    · exact False.elim (hne rfl)
    · simp only [first_rep,old_rep]
      exact recent t d k v f p hp os o _
    · simp only [first_rep,old_rep]
      rw [Finset.expect_comm]
      exact recent t d k v f (fun a b => p b a) (fun _ _ => hp _ _) os o _
    · rename_i i j
      simp only [old_rep]
      exact (keep_old t d k v f os o (fun r => p (r i) (r j)) (fun _ => hp _ _)).trans
        (ih i j (by omega))

theorem binary (os : List Op) (i j : ℕ) :
    weight t d k v f os (fun g => p (g i) (g j)) ≤
      factor^2 * 𝔼 z, 𝔼 y,
        p (represent t k f os i z) (represent t k f os j (if i = j then z else y)) := by
  by_cases h : i = j
  · subst j
    simp only [ite_true,Fintype.expect_const]
    exact (unary t d k v f os (fun a => p a a) (fun a => hp a a) i).trans
      (mul_le_mul_of_nonneg_right (by norm_num [factor]) (Finset.expect_nonneg fun _ _ => hp _ _))
  simp only [h,ite_false]
  exact distinct t d k v f p hp os i j h
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
