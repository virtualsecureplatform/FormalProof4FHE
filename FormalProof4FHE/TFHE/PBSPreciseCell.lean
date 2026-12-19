module
public import FormalProof4FHE.TFHE.PBSPreciseSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Coupled (attempt almost_zero pilot_stable)
open Tilt (high)
variable (d : ℕ) (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
  (rows : RowLaws stock)

local notation "S" => pilot s v
local notation "z₀" => center s v j
local notation "W₀" => attempt S t z₀ positive 0

def retained (R : RingTape) (r : RowWords) :=
  extreme s t v j d R r ∧ ¬ Fine.discarded s t v j R r

theorem retained_point (R : RingTape) :
    (rowDist rows).real (Set.ofPred (retained d s t v j R)) ≤
      (Native.keyLaw rows).real {x | high S t z₀ positive (Tilt.project W₀ 1) 6696 (level s d) R x} +
      (Native.keyLaw rows).real {x | high S t z₀ positive (Tilt.project W₀ (-1)) (-6696) (level s d) R x} := by
  rw [← (raw_law rows).measureReal_eq (p := retained d s t v j R)
    ((Set.to_countable _).measurableSet)]
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [almost_zero rows] with x hx
  intro h
  have hh := h.1 x hx rfl
  have hd : ¬ Fine.badPath (reference s v j (keyErrors (raw x)) t) R := h.2
  rw [raw_eq x hx] at hh hd
  apply two_signs R S t z₀ positive d x (pilot_stable s v j) (not_or.mp hd).2 _ hh
  exact fun k _ hm => hd (.inl ⟨k,hm⟩)

theorem retained_bound (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (retained d s t v j R))) ≤ 2*Real.exp (weighted s γ-threshold d) := by
  rw [← separation s d]
  have hs := pilot_stable s v j
  have hp := Tilt.tail S t z₀ positive (project W₀ 1) 6696 (Measure.dirac 0) rows hs
    (works _ _ _ _ _ hs ha (by decide)) (level s d)
  have hm := Tilt.tail S t z₀ positive (project W₀ (-1)) (-6696) (Measure.dirac 0) rows hs
    (works _ _ _ _ _ hs ha (by decide)) (level s d)
  rw [pay _ 1 (by decide)] at hp
  rw [pay _ (-1) (by decide)] at hm
  refine (Finset.expect_le_expect fun R _ => retained_point d s t v j rows R).trans ?_
  rw [Finset.expect_add_distrib]
  rw [two_mul]
  exact add_le_add hp hm

theorem cell_bound (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (extreme s t v j d R))) ≤
      2*Real.exp (weighted s γ-threshold d) + 1/2^73 := by
  have h := add_le_add (retained_bound d s t v j rows ha) (Mirror.discard s t v j rows ha)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun r hr => or_iff_not_imp_right.mpr fun hd => ⟨hr,hd⟩
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
