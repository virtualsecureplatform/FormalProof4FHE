module
public import FormalProof4FHE.TFHE.PBSCoincideAngle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (i j : Fin 2048) (v : Vector)

local notation "p" => (fun u => refTrial s t r u i)
local notation "q" => refTrial s t r v j

theorem agree {p₁ p₂ p₃ : Trial} {R : RingTape}
    (h : identical p₁ p₃ R stock.n) (h' : identical p₂ p₃ R stock.n) :
    identical p₁ p₂ R stock.n :=
  fun k hk z => (h k hk z).trans (h' k hk z).symm

theorem identify (u u' : Vector) (R : RingTape)
    (h : identical (refTrial s t r u i) (refTrial s t r u' i) R stock.n)
    (he : ¬periodic (refTrial s t r u i) R) :
    Signed.tracks (fun k => nearest (u' k).val 5) u := by
  have hc : cell (refTrial s t r u i) = cell (refTrial s t r u' i) :=
    (pilot_cell _ _ _ _ _ rfl).trans (pilot_cell _ _ _ _ _ rfl).symm
  intro k
  have hm : (refTrial s t r u i).addr.mask = lift u := pilot_mask s u i _
  have hn : (refTrial s t r u' i).addr.mask = lift u' := pilot_mask s u' i _
  have ht := angle_eq _ _ R h (common_ref s t r u u' i i).key he hc rfl rfl k
  rw [angle,angle,hm,hn] at ht
  refine ht ?_
  change |nearest (u k).val 5 - nearest (u' k).val 5| ≤ 2048
  have h₁ := (u k).isLt
  have h₂ := (u' k).isLt
  norm_num [nearest,halfStep,abs_le]
  omega

theorem multiplicity (R : RingTape) :
    (𝔼 u, flag (identical (p u) q R stock.n ∧ ¬periodic (p u) R)) ≤ 1/2^6930 := by
  by_cases h : ∃ u, identical (p u) q R stock.n
  · obtain ⟨z,hz⟩ := h
    refine le_trans ?_ (Signed.tracks_bound (fun k => nearest (z k).val 5))
    refine Finset.expect_le_expect fun u _ => monoFlag fun hu =>
      identify s t r i u z R (agree hu.1 hz) hu.2
  simp only [not_exists.mp h _,false_and,flag_false not_false,Fintype.expect_const]
  norm_num

theorem identical_mean :
    (𝔼 u, 𝔼 R, flag (identical (p u) q R stock.n)) ≤ 1/2^6930 + 1/2^8169 := by
  have hm := Finset.expect_le Finset.univ_nonempty fun R _ => multiplicity s t r i j v R
  rw [Finset.expect_comm] at hm
  have ht := add_le_add hm
    (Finset.expect_le Finset.univ_nonempty fun u _ => periodic_bound (p u))
  simp only [← Finset.expect_add_distrib] at ht
  refine le_trans ?_ ht
  refine Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => ?_
  exact flag_union fun h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
