module
public import FormalProof4FHE.TFHE.PBSPinnedFrame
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

variable (a : Option (Fin 2048))

theorem cell_point (c : Cipher) (h : active c) (y : Frame) :
    (𝔼 V, flag (fix a (Merge.frame t (attach k V) c) = y)) ≤ Response.cap := by
  rw [Response.integrate t k c h (fun z _ => flag (fix a z = y))]
  simp only [Fintype.expect_const]
  refine le_trans ?_ ((Response.angle y.2).trans ?_)
  · refine Finset.expect_le_expect fun u _ => monoFlag fun he => ?_
    rw [←Response.target_angles k c h u]
    have hf := congrArg Prod.snd he
    exact hf
  rw [Response.cap,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Merge.size

theorem cell_cost (c : Cipher) (h : active c) (g : Frame → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (𝔼 V, g (fix a (Merge.frame t (attach k V) c))) ≤ Hybrid.factor * 𝔼 y, g y := by
  have he (z : Frame) : g z = ∑ y, flag (z = y) * g y := by
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
    · rw [flag_true rfl,one_mul]
    intro y _ hy
    rw [flag_false (Ne.symm hy),zero_mul]
  rw [←Hybrid.product]
  simp_rw [show ∀ V, g (fix a (Merge.frame t (attach k V) c)) = _ from fun V => he _]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [←Finset.expect_mul]
  exact mul_le_mul_of_nonneg_right (cell_point t k a c h y) (hg _)

theorem lift (hc : supported P C)
    (F : Book → Frame → ℝ) (hn : ∀ b y, 0 ≤ F b y) :
    (𝔼 V, let b := replay t k f C os V; flag (enabled P os.length o b) * F b (fix a (frameAt t k o b V))) ≤
      Hybrid.factor * 𝔼 V, 𝔼 y, F (replay t k f C os V) y := by
  refine le_trans (frames t k f os o P C hc (fun b z => F b (fix a z))).le ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun V _ => ?_
  let b := replay t k f C os V
  change flag (enabled P os.length o b) * (𝔼 U, F b (fix a (frameAt t k o b U))) ≤ _
  by_cases h : enabled P os.length o b
  · rw [flag_true h,one_mul]
    exact cell_cost t k a _ (active_of_ready P h) _ (hn b)
  rw [flag_false h,zero_mul]
  exact mul_nonneg (by norm_num [Hybrid.factor]) (Finset.expect_nonneg fun _ _ => hn _ _)
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
