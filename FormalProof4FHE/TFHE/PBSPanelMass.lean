module
public import FormalProof4FHE.TFHE.PBSPanelAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (t : Twiddles) (q : Secret) (r : RowWords) (bits : Bits) (e : Noise)
local notation "K" => fun R : RingTape => ((q,R,r) : Response.Fixed)

def event (a : Batch 28) :=
  separate (trace t (a.1,a.2.2.1,a.2.2.2.2) a.2.2.2.1 bits a.2.1.2 a.2.1.1)

def share : ℝ := 1 / (Fintype.card (MasksIn 28) : ℝ)

theorem share_pos : 0 < share := by unfold share;positivity

def indicator (R : RingTape) (V : SwitchMasks) (m : MasksIn 28) :=
  flag (separate (trace t ((K) R) V bits e m))

theorem sum_witness {A : Type} [Fintype A] (p : A → Prop) {a : A} (ha : p a) :
    1 ≤ ∑ b, flag (p b) := by
  rw [←flag_true ha]
  exact Finset.single_le_sum (f := fun b => flag (p b)) (fun _ _ => flag_nonneg _)
    (Finset.mem_univ a)

theorem one (R : RingTape) (V : SwitchMasks) :
    (1 - flag (thin t q r bits e R V)) * share ≤
      𝔼 m, indicator t q r bits e R V m := by
  by_cases h : thin t q r bits e R V
  · rw [flag_true h,sub_self,zero_mul]
    exact Finset.expect_nonneg fun _ _ => flag_nonneg _
  obtain ⟨m,hm⟩ := achievable t ((K) R) V bits e h
  rw [flag_false h,sub_zero,one_mul,share,Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact sum_witness (fun a => separate (trace t ((K) R) V bits e a)) hm

theorem independent_count :
    (1 - 1/2^47) * share ≤ 𝔼 R, 𝔼 V, 𝔼 m, indicator t q r bits e R V m := by
  refine le_trans ?_ (Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun V _ =>
    one t q r bits e R V)
  simp only [←Finset.expect_mul,Finset.expect_sub_distrib,Fintype.expect_const]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (sparse_bound t q r bits e) 1) share_pos.le
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
