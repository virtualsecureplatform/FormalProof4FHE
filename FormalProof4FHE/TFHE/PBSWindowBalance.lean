module
public import FormalProof4FHE.TFHE.PBSWindowRamp
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

def total (p : ℕ → ℝ) (h g : ℕ) := ∑ i ∈ Finset.range h, p (g+i)

theorem telescope (p : ℕ → ℝ) (h g : ℕ) :
    total p g h - total p g 0 = total p h g - total p h 0 := by
  have he := Finset.sum_range_add p h g
  rw [Nat.add_comm,Finset.sum_range_add] at he
  simp only [total,zero_add]
  linarith only [he]

theorem weighted_eq (hd : 42 ≤ d) (i g : ℕ) :
    weighted rows t b d i g =
      total (risk rows t b d) g i - g * risk rows t b d i := by
  rw [ramp_eq,total]
  simp only [add rows t b hd,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,add_sub_cancel_left]

theorem balance (hd : 42 ≤ d) (h g : ℕ) :
    total (risk rows t b d) h g - total (risk rows t b d) h 0 =
      g * (risk rows t b d h - risk rows t b d 0) + discrepancy rows t b d h g := by
  rw [← telescope, signed,weighted_eq rows t b hd, weighted_eq rows t b hd]
  ring

theorem hit_eq (d i g : ℕ) (k : Key) (z : Frame)
    (h : Backward.layer (advanceState t) (Backward.bad t d) (Backward.allowed t d) i k z) :
    ramp t d g k z = ((g-(i+1):ℕ):ℝ) := by
  have hv (j : ℕ) : Backward.danger t d j k z ↔ i < j := by
    rw [Backward.danger,Backward.hit]
    exact ⟨fun ⟨a,ha,h'⟩ => (Backward.unique _ _ _ k z a i h' h) ▸ ha,fun hi => ⟨i,hi,h⟩⟩
  unfold ramp visits
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ,ih,hv]
    by_cases he : i < g
    · rw [flag_true he,show g+1-(i+1) = g-(i+1)+1 by omega,Nat.cast_succ]
    rw [flag_false he,show g+1-(i+1) = 0 by omega,show g-(i+1) = 0 by omega,add_zero]
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
