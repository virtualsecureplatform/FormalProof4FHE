module
public import FormalProof4FHE.TFHE.PBSHarmonicPool
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chord
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
open Harmonic (Tuple)
variable (cs : Log n Cipher) (u : Fin n → Vector) (y : Log n ColumnLaw.Cell)

def factor (k : Z) :=
  if k = 0 then (1:ℝ) else min 1 ((1/16)/‖chi k-1‖)

theorem nonneg (k : Z) : 0 ≤ factor k := by unfold factor;split <;> positivity
theorem top (k : Z) : factor k ≤ 1 := by unfold factor;split <;> simp

variable (r : Cipher × Vector) (z : ColumnLaw.Cell)

theorem length :
    (Finset.univ.filter fun a => ColumnLaw.see s x i r a = z).card ≤ 32 := by
  rw [show 32 = (Finset.univ : Finset SliceCell.Low).card by simp [SliceCell.Low]]
  refine Finset.card_le_card_of_injOn SliceCell.low (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb he
  have h := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have h' := (SliceCell.equal_iff s (Response.lowPhase s x r.1 0) r.2 i a b).mp h
  exact SliceCell.parts.injective (Prod.ext h'.1 he)

theorem mass_le : (𝔼 a, flag (ColumnLaw.see s x i r a = z)) ≤ 1/2048 := by
  let P := fun a => ColumnLaw.see s x i r a = z
  have he : (∑ a, flag (P a)) = ((Finset.univ.filter P).card : ℝ) := by
    rw [←Finset.sum_boole]
    exact Finset.sum_congr rfl fun a _ => by
      change flag (P a) = if P a then 1 else 0
      by_cases h : P a <;> simp [h]
  rw [Fintype.expect_eq_sum_div_card,he,Fintype.card_fin]
  have hc : ((Finset.univ.filter P).card:ℝ) ≤ 32 := by exact_mod_cast length s x i r z
  linarith only [hc]

theorem piece_le (k v : Z) :
    ‖piece (fun a => ColumnLaw.see s x i r a = z) k v‖ ≤ (1/2048)*factor k := by
  have he := (mass _ k v).trans (mass_le s x i r z)
  unfold factor
  split
  · rwa [mul_one]
  next hk =>
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2048),mul_one,← mul_div_assoc]
    refine le_min he ?_
    rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (mt (primitive k).mp hk))),mul_comm]
    exact (Harmonic.endpoint _ k v (Harmonic.consecutive s x i r z)).trans_eq (by norm_num)
end Circuit.Chord
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
