module
public import FormalProof4FHE.TFHE.PBSPinnedUnary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} (P : ι → ℕ) (C : Cells)
open scoped Classical

open Hybrid (represent ciphertext factor first_rep old_rep multiplier computed)

theorem pair_flag (A B : Prop) : flag (A ∧ B) = flag A * flag B := by
  by_cases h : A
  · simp only [h,true_and,flag_true trivial,one_mul]
  simp only [h,false_and,flag_false not_false,zero_mul]

theorem rev_pair_flag (A B : Prop) : flag (A ∧ B) = flag B * flag A := by rw [pair_flag,mul_comm]

theorem zero_left (i : ℕ) :
    multiplier (o::os) (0,i+1) = factor * rate os.length i := by
  simp only [multiplier,computed,rate,Nat.zero_ne_add_one,ite_false,
    List.length_cons,Nat.zero_lt_succ,true_and,Nat.succ_lt_succ_iff]
  split <;> simp only [sq,mul_one]

theorem zero_right (i : ℕ) :
    multiplier (o::os) (i+1,0) = factor * rate os.length i := by
  simp only [multiplier,computed,rate,Nat.succ_ne_zero,ite_false,
    List.length_cons,Nat.zero_lt_succ,and_true,Nat.succ_lt_succ_iff]
  split <;> simp only [sq,mul_one]

theorem old_rate (i j : ℕ) :
    multiplier (o::os) (i+1,j+1) = multiplier os (i,j) := by
  simp only [multiplier,computed,Nat.succ.injEq,List.length_cons,Nat.succ_lt_succ_iff]

theorem pair (hc : supported P C) (p : Cipher → Cipher → ℝ)
    (hp : ∀ a b, 0 ≤ p a b) (i j : ℕ) :
    (𝔼 V, let b := replay t k f C os V; flag (earlier P b os.length i ∧ earlier P b os.length j) *
      p (b.regs i) (b.regs j)) ≤
      multiplier os (i,j) * 𝔼 z, 𝔼 y, p (represent t k f os i z)
        (represent t k f os j (Hybrid.second (i,j) z y)) := by
  induction os generalizing i j with
  | nil =>
    simp only [earlier,replay,List.length_nil,Nat.not_lt_zero,IsEmpty.forall_iff,
      and_self,flag_true trivial,represent,ite_false,Nat.sub_zero,Fintype.expect_const,one_mul]
    exact le_mul_of_one_le_left (hp _ _) (by unfold multiplier factor; split_ifs <;> norm_num)
  | cons a os ih =>
    cases i <;> cases j
    · simp only [and_self,Hybrid.second,ite_true,Fintype.expect_const]
      simpa only [multiplier,rate,ite_true,List.length_cons,Nat.zero_lt_succ] using
        unary t k f (a::os) P C hc (fun x => p x x) (fun x => hp x x) 0
    · rename_i j
      simp only [replay,List.length_cons,latest,prior,newest,preceding,first_rep,
        old_rep,zero_left,Hybrid.second,Nat.zero_ne_add_one,ite_false,pair_flag,mul_assoc]
      simpa only [mul_assoc] using recent t k f os a P C hc p hp j
    · rename_i i
      simp only [replay,List.length_cons,latest,prior,newest,preceding,first_rep,
        old_rep,zero_right,Hybrid.second,Nat.succ_ne_zero,ite_false]
      simp only [rev_pair_flag,mul_assoc]
      conv_rhs => arg 2; arg 2; rw [Finset.expect_comm]
      simpa only [mul_assoc] using recent t k f os a P C hc
        (fun x y => p y x) (fun _ _ => hp _ _) i
    · rename_i i j
      simp only [replay,List.length_cons,prior,preceding,old_rep,old_rate,Hybrid.second,Nat.succ.injEq]
      exact ih i j
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
