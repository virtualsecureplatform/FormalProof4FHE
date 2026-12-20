module
public import FormalProof4FHE.TFHE.PBSPrefixStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

open Harmonic (Tuple requests dot residual)
variable (p : ℕ) (k l : Tuple n)

theorem unique (hf : full cs p) (hk : ∀ d, dot k (requests cs d) = 0)
    (hl : ∀ d, dot l (requests cs d) = 0)
    (he : ∀ i : Fin n, p ≤ i.val → k i = l i) : k = l := by
  by_contra hn
  let M := Finset.univ.filter fun i => k i ≠ l i
  have hm : M.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := M.max' hm
  have hj : k j ≠ l j := (Finset.mem_filter.mp (M.max'_mem hm)).2
  obtain ⟨d,hd,hu⟩ := hf j (lt_of_not_ge fun h => hj (he j h))
  have hz : dot (k-l) (requests cs d) = 0 := by
    rw [Harmonic.swap,Harmonic.diff,Harmonic.swap _ k,Harmonic.swap _ l,hk,hl,sub_zero]
  rw [dot,Finset.sum_eq_single j] at hz
  · rw [Pi.sub_apply,requests,hu,mul_one] at hz
    exact hj (sub_eq_zero.mp hz)
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · rw [requests,hd _ (mem cs j i h),mul_zero]
    have hh : k i = l i := by
      by_contra hn
      exact h.not_ge (M.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    rw [Pi.sub_apply,hh,sub_self,zero_mul]
  simp

theorem suffix (hf : full cs p) (hk : k ∈ Harmonic.residual (requests cs))
    (hl : l ∈ Harmonic.residual (requests cs)) (he : ∀ i : Fin n, p ≤ i.val → k i = l i) : k = l :=
  unique cs p k l hf ((Harmonic.mem _ _).mp hk).2 ((Harmonic.mem _ _).mp hl).2 he
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
