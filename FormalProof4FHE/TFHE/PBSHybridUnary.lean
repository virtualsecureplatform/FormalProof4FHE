module
public import FormalProof4FHE.TFHE.PBSHybridCount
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

def represent (os : List Op) (i : ℕ) (z : Frame) :=
  if i < os.length then ciphertext t k z else f (i-os.length)

theorem first_rep (os : List Op) (o : Op) (z : Frame) :
    represent t k f (o::os) 0 z = ciphertext t k z := by simp [represent]

theorem old_rep (os : List Op) (o : Op) (i : ℕ) (z : Frame) :
    represent t k f (o::os) (i+1) z = represent t k f os i z := by simp [represent]

def older (g : Registers) : Registers := fun i => g (i+1)

theorem drop (o : Op) (p : Registers → ℝ) (hp : ∀ g, 0 ≤ p g) :
    advance t d k v f o (fun g => p (older g)) ≤ p f := by
  refine Finset.expect_le Finset.univ_nonempty fun W _ => ?_
  exact mul_le_of_le_one_left (hp f)
    ((monoFlag (b := True) fun _ => trivial).trans_eq (flag_true trivial))

theorem keep_old (os : List Op) (o : Op) (p : Registers → ℝ) (hp : ∀ g, 0 ≤ p g) :
    weight t d k v f (o::os) (fun g => p (older g)) ≤ weight t d k v f os p := by
  rw [weight]
  exact monotone _ _ _ _ _ _ fun g => drop t d k (logic v os) g o p hp

theorem unary (os : List Op) (p : Cipher → ℝ) (hp : ∀ a, 0 ≤ p a) (i : ℕ) :
    weight t d k v f os (fun g => p (g i)) ≤ factor * 𝔼 z, p (represent t k f os i z) := by
  induction os generalizing i with
  | nil =>
    simp only [weight,represent,List.length_nil,Nat.not_lt_zero,ite_false,Nat.sub_zero,
      Fintype.expect_const]
    exact le_mul_of_one_le_left (hp _) (by norm_num [factor])
  | cons o os ih =>
    cases i with
    | zero =>
      simp only [first_rep,weight]
      refine (monotone t d k v f os fun g => lift t d k (logic v os) g o
        (fun r => p (r 0)) (fun _ => hp _)).trans ?_
      exact constant _ _ _ _ _ _ _
        (mul_nonneg (by norm_num [factor]) (Finset.expect_nonneg fun _ _ => hp _))
    | succ i =>
      simp only [old_rep]
      exact (keep_old t d k v f os o (fun r => p (r i)) (fun _ => hp _)).trans (ih i)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
