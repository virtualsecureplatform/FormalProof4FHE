import FormalProof4FHE.LWE.GSWOneCircularOrientationEntropyBand

/-! # The remaining security condition for the original fresh key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct (coin coin_nonneg coin_sum moment_exact product_mean factor_sq
  energy factor signal)
open Real (log exp)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## A shrinking logarithmic width at the original dimensions -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionSize (low)
open OrientationResidual (residual)
open WalshBand (contrast)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "H" => OrientationBudget.rounds d k
local notation "g" => ProjectionSize.length d k
local notation "κ" => k+1
local notation "L" => OrientationBudget.divisor d k
local notation "rdy" => 2^16 ≤ ratio d k
local notation "hdim" => d (atRoot k) ≤ dimension (atRoot k)

def terms (D : ℕ → ℕ) (i : ℕ) := 16*2^(OrientationBudget.price D i)

noncomputable def radius (D : ℕ → ℕ) (i : ℕ) := step (terms D i)

local notation "M" => terms d k

theorem terms_le : 2 ≤ M ∧ M+1 ≤ 2^H := by
  have hp : 2 ≤ M := by
    unfold terms
    have : 0 < 2^(OrientationBudget.price d k) := by positivity
    omega
  rw [← OrientationBudget.round_cost]
  exact ⟨hp,show M+1 ≤ M^2 by nlinarith⟩

theorem capacity (hr : rdy) : M^2 * (g+k+2) ≤ N := by
  have hu := (OrientationBudget.range k d hr).2.1
  rw [← OrientationBudget.round_cost,ratio,Nat.le_div_iff_mul_le
    (OrientationBudget.divisor_pos k d)] at hu
  rw [dim_formula]
  calc
    _ ≤ M^2 * (2*L) := Nat.mul_le_mul_left _ (by unfold OrientationBudget.divisor; omega)
    _ = 2*(M^2*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

theorem growth (hd : hdim) (hk : 2^20 ≤ κ) : κ^3 < (2^8*M)^4 := by
  have hr := OrientationBudget.minimum k d hd hk
  have hu := (OrientationBudget.range k d hr).2.2
  rw [← OrientationBudget.round_cost,ratio,Nat.div_lt_iff_lt_mul
    (OrientationBudget.divisor_pos k d)] at hu
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ κ^7 from Nat.zero_le _)
  calc
    _ = (κ^5)^2 := by ring
    _ < (4*M^2*L)^2 := Nat.pow_lt_pow_left hu (by decide)
    _ = (4*M^2)^2*L^2 := by ring
    _ ≤ (4*M^2)^2*(2^28*κ^7) := Nat.mul_le_mul_left _
      (OrientationBudget.divisor_le k d hd (by norm_num at hk; omega))
    _ = _ := by ring

theorem terms_tendsto (hd : ∀ i, d i ≤ dimension i) : Tendsto (terms d) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (2^20),eventually_ge_atTop ((2^8*b)^4)] with i hi hb
  by_contra! h
  exact (growth i d (hd _) (hi.trans (Nat.le_succ i))).not_ge
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.le) _).trans (hb.trans
      ((Nat.le_succ i).trans (Nat.le_self_pow (by decide) _))))

theorem shrinking (hd : ∀ i, d i ≤ dimension i) : Tendsto (radius d) atTop (nhds 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp (terms_tendsto d hd)

end

/-! ## The residual on the shrinking Walsh band -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionSize (low)
open OrientationResidual (residual)
open WalshBand (contrast)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "H" => OrientationBudget.rounds d k
local notation "Half" => (1/2:ℝ)^k
local notation "rdy" => 2^16 ≤ ratio d k

noncomputable def restricted (F : Family) :=
  if hk : scaleOK then
    |contrast (low k d H) (retained limit (radius d k) (response k d hk F))|
  else 0

/-- This finite estimate needs no complexity hypothesis and works
for the conditional response of every observer family. -/
theorem finite (hr : rdy) (F : Family) :
    |residual k d F - restricted k d F| ≤ Half := by
  by_cases hk : scaleOK
  · have hex (x : im) : (2^width (atRoot k) : ℕ) • x = 0 := by
      funext i
      rw [Pi.smul_apply,Pi.zero_apply,← show modulus (atRoot k) = 2^width (atRoot k)
        by unfold modulus; rfl,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    obtain ⟨hm,hh⟩ := terms_le k d
    have h := compare (low k d H) (ProjectionSize.representative k d H) hex
      (response k d hk F) hm hh (capacity k d hr) (limit_close hm) (PivotSpectrum.bound k d hk F)
    rw [OrientationResidual.residual,restricted,dite_eq_left hk,dite_eq_left hk,
      ProjectionCells.dependent_eq,ProjectionCells.separate_eq]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (h.trans_eq ?_)
    rw [ProjectionSize.card,Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc,← mul_pow]
    norm_num
  rw [OrientationResidual.residual,restricted,dite_eq_right hk,dite_eq_right hk,sub_zero,abs_zero]
  positivity

end

/-! ## An equivalent security goal on a shrinking band -/

section

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
variable (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)

include hd hl hD in
theorem close :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        restricted i d (restored i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (OrientationResidual.close d hd hl P D hD) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop (2^20)] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ (OrientationResidual.residual i d (restored i (D i))) _).trans ?_
  exact add_le_add le_rfl (finite i d (OrientationBudget.minimum i d (hd _)
    (hi.trans (Nat.le_succ i))) _)

include hd hl hD in
theorem test_iff :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (restricted i d (restored i (D i)))) := by
  have he := close d hd hl P D hD
  constructor
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h he)
    linarith only [neg_le_abs (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (D i) - restricted i d (restored i (D i)))]
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h he)
    linarith only [le_abs_self (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (D i) - restricted i d (restored i (D i)))]

include hd hl in
/-- For general polynomial-size stored observers the contribution of the
shrinking band still has to be controlled. -/
theorem circular_iff :
    Circular ↔ ∀ (Q : Polynomial ℕ) (E : ∀ i, ViewObserver i), Small E Q →
      negligible (fun i ↦ ENNReal.ofReal (restricted i d (restored i (E i)))) :=
  ⟨fun h Q E hE ↦ (test_iff d hd hl Q E hE).mp (h Q E hE),
   fun h Q E hE ↦ (test_iff d hd hl Q E hE).mpr (h Q E hE)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
