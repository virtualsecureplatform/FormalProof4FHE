module
public import FormalProof4FHE.TFHE.PBSRMSSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
open Coupled (attempt almost_zero pilot_stable)
open Tilt (high)
variable (q : Rate) (n : ℕ) (d : ℕ) (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
  (rows : RowLaws stock)

local notation "S" => pilot s v
local notation "z₀" => center s v j
local notation "W₀" => attempt S t z₀ positive 0

theorem fits (hn : n ≤ 222) : (Dyadic.bound n:ℝ) ≤ 1360800000 := by
  have hh : Dyadic.bound n ≤ 1360800000 := by
    unfold Dyadic.bound cutoff logTwoUpper
    linarith only [show (n:ℚ) ≤ 222 by exact_mod_cast hn]
  exact_mod_cast hh

def retained (R : RingTape) (r : RowWords) :=
  Spectral.extreme s t v j d R r ∧ ¬ discarded n s t v j R r

theorem retained_point (hn : n ≤ 222) (R : RingTape) :
    (rowDist rows).real (Set.ofPred (retained n d s t v j R)) ≤
      (Native.keyLaw rows).real {x | high S t z₀ positive (project q W₀ 1) (tilt q) (level q n s d) R x} +
      (Native.keyLaw rows).real {x | high S t z₀ positive (project q W₀ (-1)) (-(tilt q)) (level q n s d) R x} := by
  rw [← (raw_law rows).measureReal_eq (p := retained n d s t v j R)
    ((Set.to_countable _).measurableSet)]
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [almost_zero rows] with x hx
  intro h
  have hh := h.1 x hx rfl
  have hd : ¬ badPath n (reference s v j (keyErrors (raw x)) t) R := h.2
  rw [raw_eq x hx] at hh hd
  apply two_signs q n R S t z₀ positive d x (pilot_stable s v j) (not_or.mp hd).2 _
    (hh (Spectral.retained (fits n hn) S t z₀ positive x R (not_or.mp hd).2))
  exact fun k _ hm => hd (.inl ⟨k,hm⟩)

theorem retained_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (retained n d s t v j R))) ≤ 2*Real.exp (Dyadic.weighted q s (γ q)-threshold q n d) := by
  rw [← separation q n s d]
  have hs := pilot_stable s v j
  have hp := Tilt.tail S t z₀ positive (project q W₀ 1) (tilt q) (Measure.dirac 0) rows hs
    (works q _ _ _ _ _ hs ha (by decide)) (level q n s d)
  have hm := Tilt.tail S t z₀ positive (project q W₀ (-1)) (-(tilt q)) (Measure.dirac 0) rows hs
    (works q _ _ _ _ _ hs ha (by decide)) (level q n s d)
  rw [pay q _ 1 (by decide)] at hp
  rw [pay q _ (-1) (by decide)] at hm
  refine (Finset.expect_le_expect fun R _ => retained_point q n d s t v j rows hn R).trans ?_
  rw [Finset.expect_add_distrib]
  rw [two_mul]
  exact add_le_add hp hm

theorem cell_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (Spectral.extreme s t v j d R))) ≤
      2*Real.exp (Dyadic.weighted q s (γ q)-threshold q n d) + 1/2^n := by
  have h := add_le_add (retained_bound q n d s t v j rows hn ha) (Dyadic.discard n s t v j rows (by omega) ha)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans ?_ h
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun r hr => or_iff_not_imp_right.mpr fun hd => ⟨hr,hd⟩
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
