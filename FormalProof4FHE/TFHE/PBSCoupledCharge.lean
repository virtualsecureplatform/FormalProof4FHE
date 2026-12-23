module
public import FormalProof4FHE.TFHE.PBSCoupledCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

variable (q : Certificate) (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
  (rows : RowLaws stock)

local notation "S" => pilot s v
local notation "z₀" => center s v j
local notation "W₀" => Trial.weights (attempt S t z₀ positive 0)

def retained (R : RingTape) (r : RowWords) :=
  extreme s t v j q.limits.d R r ∧ ¬ discarded s t v j R r

theorem retained_point (hq : accepts q) (hl : FitsKey q.limits s) (R : RingTape) :
    (rowDist rows).real (Set.ofPred (retained q s t v j R)) ≤
      (Native.keyLaw rows).real {x | high S t z₀ positive W₀ 8192 q.bits R x} +
      (Native.keyLaw rows).real {x | high S t z₀ positive (-W₀) (-8192) q.bits R x} := by
  rw [← (raw_law rows).measureReal_eq (p := retained q s t v j R)
    ((Set.to_countable _).measurableSet)]
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [almost_zero rows] with x hx
  intro h
  have hh := h.1 x hx rfl
  have hd : ¬ badPath (reference s v j (keyErrors (raw x)) t) R := h.2
  rw [raw_eq x hx] at hh hd
  apply signed R S t z₀ positive q x (pilot_stable s v j) hq
    (show FitsKey q.limits S from ⟨hl.low,hl.high⟩) (not_or.mp hd).2 _ hh
  exact fun k _ hm => hd (.inl ⟨k,hm⟩)

theorem retained_bound (hq : accepts q) (hl : FitsKey q.limits s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (retained q s t v j R))) ≤ 2/2^q.bits := by
  have hw := (attempt S t z₀ positive 0).weights_le
  have hn (i k) : |(-W₀) i k| ≤ 1 := by simpa using hw i k
  have hp := tail S t z₀ positive W₀ 8192 (Measure.dirac 0) rows (pilot_stable s v j) hw q.bits
  have hm := tail S t z₀ positive (-W₀) (-8192) (Measure.dirac 0) rows (pilot_stable s v j) hn q.bits
  refine (Finset.expect_le_expect fun R _ => retained_point q s t v j rows hq hl R).trans ?_
  rw [Finset.expect_add_distrib]
  exact (add_le_add hp hm).trans_eq (by ring)

theorem cell_bound (hq : accepts q) (hl : FitsKey q.limits s) (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (extreme s t v j q.limits.d R))) ≤
      2/2^q.bits + 9/2^63 := by
  have h := add_le_add (retained_bound q s t v j rows hq hl) (discard_bound s t v j rows ha)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ (h.trans (add_le_add_right (by norm_num) _))
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun r hr => or_iff_not_imp_right.mpr fun hd => ⟨hr,hd⟩

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
