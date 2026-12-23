module
public import FormalProof4FHE.TFHE.PBSCountdownSelect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Merge (Key Frame)
open Response (attach)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
variable (k : Response.Fixed) (z : Frame)
local notation "μ" => Merge.keys rows

def peak (j : ℕ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun y : Frame => |Response.bias t d k y j|)

theorem le_peak (j : ℕ) : |Response.bias t d k z j| ≤ peak t d k j :=
  Finset.le_sup' (fun y : Frame => |Response.bias t d k y j|) (Finset.mem_univ z)

theorem positive (j : ℕ) : 0 ≤ peak t d k j :=
  (abs_nonneg _).trans (le_peak t d k (Classical.ofNonempty) j)

def worst (j : ℕ) := Response.mean rows (fun a => peak t d a j)
def sum (g : ℕ) := ∑ j ∈ Finset.range g, worst rows t d j

theorem worst_le (hd : 42 ≤ d) (j : ℕ) (hj : j ≤ 5516) :
    worst rows t d j ≤ Parity.charge j := by
  have hm (a : Response.Fixed) : ∃ y, peak t d a j = |Response.bias t d a y j| := by
    obtain ⟨y,_,hy⟩ := Finset.exists_max_image (Finset.univ : Finset Frame)
      (fun u => |Response.bias t d a u j|) Finset.univ_nonempty
    exact ⟨y,le_antisymm (Finset.sup'_le _ _ hy) (le_peak t d a y j)⟩
  choose y hy using hm
  unfold worst
  simp only [hy]
  exact selected rows t d hd y j hj

theorem summed (hd : 42 ≤ d) (g : ℕ) (hg : g ≤ 5516) :
    sum rows t d g ≤ Parity.reserve g := by
  induction g with
  | zero =>
    rw [sum,Finset.sum_range_zero]
    exact mul_nonneg (by norm_num) (Parity.charge_nonneg _)
  | succ g ih =>
    rw [sum,Finset.sum_range_succ,←Parity.reserve_step hg,add_comm]
    exact add_le_add (worst_le rows t d hd g (by omega)) (ih (by omega))

theorem excess (j : ℕ) :
    Response.excess rows t d j ≤ worst rows t d j := by
  refine Response.mean_le rows fun a => Finset.expect_le Finset.univ_nonempty fun y _ => ?_
  exact max_le ((le_abs_self _).trans (le_peak t d a y j)) (positive t d a j)

theorem running (hd : 42 ≤ d) (g : ℕ) (hg : g ≤ 5516) :
    Response.running rows t d g ≤ Parity.reserve g :=
  (Finset.sum_le_sum fun j _ => excess rows t d j).trans (summed rows t d hd g hg)

theorem first (hd : 42 ≤ d) : Response.running rows t d 5000 ≤ 1/2^61 :=
  (running rows t d hd 5000 (by decide)).trans Parity.first5000
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
