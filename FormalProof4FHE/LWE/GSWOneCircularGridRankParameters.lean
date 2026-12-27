import FormalProof4FHE.LWE.GSWOneCircularGridRankComparison

/-! # Space for rank after paying for all binary counts -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GridRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open Extrapolate (score)
open PairBalance (test)
open RelativeMask (move localTest preserve Approx)

open NativeHints (expose observeBody translated translate_body)
open NativeCarry (shift cancel)
open ParityGrid (Layout encode code free place Place)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "t" => Nat.nthRoot 16 k

open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open ParityGrid (root_low root_high index_bound side)

def overhead (d : ℕ) := Nat.clog 2 (N+1)*d + 2*k+3

def bits (a d : ℕ) := free k (a+2) - overhead k d

def budget (a d : ℕ) := 2^bits k a d

theorem price (a d : ℕ) (h : overhead k d ≤ free k (a+2)) :
    2*k ≤ free k (a+2) ∧ (N+1)^d * (4*(budget k a d+1)) ≤ 2^(free k (a+2)-2*k) := by
  unfold overhead at h
  refine ⟨by omega,?_⟩
  have hb : budget k a d + 1 ≤ 2 * budget k a d := by
    have hp : 0 < budget k a d := by unfold budget; positivity
    omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (N+1)) d)
    (Nat.mul_le_mul_left 4 hb)).trans ?_
  rw [budget,bits,overhead,show 4 = 2^2 from rfl,← pow_mul,← pow_succ',← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem log_size : Nat.clog 2 (N+1) ≤ 82*(t+1) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have ha : k+1 ≤ (2^(t+1))^16 :=
    (root_high k).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [size_eq]
  calc
    _ ≤ 4*(k+1)^5 := by
      have : 0 < (k+1)^5 := by positivity
      omega
    _ ≤ 4*((2^(t+1))^16)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 5)
    _ ≤ _ := by
      rw [show 4 = 2^2 from rfl,← pow_mul,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem overhead_le {p d : ℕ} (hp : 16 ≤ p) (hd : d ≤ 27*(t+1)^p) :
    overhead k d ≤ 2300*(t+1)^(p+1) := by
  have ha : k+1 ≤ (t+1)^(p+1) :=
    (root_high k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : Nat.clog 2 (N+1)*d ≤ 2214*(t+1)^(p+1) := by
    refine (Nat.mul_le_mul (log_size k) hd).trans_eq ?_
    ring
  unfold overhead
  omega

theorem small {p d a : ℕ} (hp : 16 ≤ p) (he : (p+2)*(a+2) ≤ 80)
    (hd : d ≤ 27*(t+1)^p) (c : ℕ) (hc : c*2300*2^(p+1)+2 ≤ t) :
    c * overhead k d ≤ free k (a+2) := by
  have hu : 1 ≤ t := by omega
  have hs : t^(p+2) ≤ free k (a+2) + 1 := by
    rw [side k (by omega),Nat.le_nthRoot_iff (by omega),← pow_mul,size_eq]
    calc
      _ ≤ t^80 := Nat.pow_le_pow_right hu he
      _ = (t^16)^5 := pow_mul _ 16 5
      _ ≤ (k+1)^5 := Nat.pow_le_pow_left ((root_low k).trans (Nat.le_succ k)) 5
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have hh : c * overhead k d < t^(p+2) := by
    calc
      _ ≤ c * (2300*(t+1)^(p+1)) := Nat.mul_le_mul_left _ (overhead_le k hp hd)
      _ ≤ c * (2300*(2*t)^(p+1)) := by gcongr; omega
      _ = (c*2300*2^(p+1))*t^(p+1) := by rw [mul_pow]; ring
      _ < t*t^(p+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := (pow_succ' _ _).symm
  omega

theorem rate_three (c : ℕ) :
    ∀ᶠ i in atTop, c*overhead i (twoWidths (atRoot i)) ≤ free i 4 := by
  filter_upwards [eventually_ge_atTop ((c*2300*2^17+2)^16),eventually_ge_atTop 9] with i hi hk
  refine small i (a := 2) (p := 16) (by decide) (by decide) ?_ c
    ((Nat.le_nthRoot_iff (by decide : (16:ℕ) ≠ 0)).mpr hi)
  unfold twoWidths
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (index_bound i hk) 2)).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

open Tangent.Clique.Direct.Reorder.Block (cubic)

theorem rate_two (c : ℕ) :
    ∀ᶠ i in atTop, c*overhead i (cubic (atRoot i)) ≤ free i 3 := by
  filter_upwards [eventually_ge_atTop ((c*2300*2^25+2)^16),eventually_ge_atTop 9] with i hi hk
  refine small i (a := 1) (p := 24) (by decide) (by decide) ?_ c
    ((Nat.le_nthRoot_iff (by decide : (16:ℕ) ≠ 0)).mpr hi)
  unfold cubic
  refine (Nat.pow_le_pow_left (index_bound i hk) 3).trans ?_
  rw [mul_pow,← pow_mul]
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.GridRank
