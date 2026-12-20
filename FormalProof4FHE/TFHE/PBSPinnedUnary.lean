module
public import FormalProof4FHE.TFHE.PBSPinnedEarlier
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
open Hybrid (represent ciphertext factor first_rep old_rep multiplier)
variable (hc : supported P C)
include hc

def rate (n i : ℕ) := if i < n then factor else 1

theorem unary (p : Cipher → ℝ) (hp : ∀ a, 0 ≤ p a) (i : ℕ) :
    (𝔼 V, let b := replay t k f C os V; flag (earlier P b os.length i) * p (b.regs i)) ≤
      rate os.length i * 𝔼 z, p (represent t k f os i z) := by
  induction os generalizing i with
  | nil =>
    simp only [earlier,replay,List.length_nil,Nat.not_lt_zero,IsEmpty.forall_iff,
      flag_true trivial,rate,represent,ite_false,Nat.sub_zero,Fintype.expect_const,one_mul,le_refl]
  | cons o os ih =>
    cases i with
    | zero =>
      simp only [replay,List.length_cons,latest,newest,rate,Nat.zero_lt_succ,
        ite_true,first_rep]
      simpa only [Fintype.expect_const] using lift t k f os o P C (C os.length) hc
        (fun _ y => p (ciphertext t k y)) (fun _ _ => hp _)
    | succ i =>
      simp only [replay,List.length_cons,prior,preceding,old_rep]
      simpa only [rate,Nat.succ_lt_succ_iff] using ih i

theorem recent (p : Cipher → Cipher → ℝ) (hp : ∀ a b, 0 ≤ p a b) (i : ℕ) :
    (𝔼 V, let b := replay t k f C os V; flag (enabled P os.length o b) * (flag (earlier P b os.length i) *
             p (ciphertext t k (fix (C os.length) (frameAt t k o b V))) (b.regs i))) ≤
      factor * rate os.length i * 𝔼 z, 𝔼 y, p (ciphertext t k z) (represent t k f os i y) := by
  refine le_trans (lift t k f os o P C (C os.length) hc (fun b y =>
    flag (earlier P b os.length i) * p (ciphertext t k y) (b.regs i))
      (fun _ _ => mul_nonneg (flag_nonneg _) (hp _ _))) ?_
  rw [Finset.expect_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [factor])
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun z _ =>
    unary t k f os P C hc _ (hp (ciphertext t k z)) i
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
