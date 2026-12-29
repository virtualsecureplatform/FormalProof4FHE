import FormalProof4FHE.LWE.GSWOneCircularPhaseTrialsPrice

/-! # Trial parameters for the four-phase estimate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseVertices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)

open CleanTrials (depth)

open StableRecords (order)
open FreeSet (rounds)
open PrecisionBudget (span)

/-! ## Choosing two rates strictly above the four-phase radius -/

section

noncomputable def cutoff := 1 - PhaseClipping.radius

noncomputable def base (a : ℝ) := 2/a + PhaseClipping.radius

structure Rates (p : ℝ) where
  a : ℝ
  r : ℝ
  q : ℝ
  c : ℕ
  ha : 1 ≤ a
  hr : 1/4 ≤ r
  h₁ : r ≤ 1
  hq : 0 ≤ q
  hp : p + q < 1
  up : 2 ≤ (q/r)^c
  down : 2 ≤ (r/base a)^c

theorem base_pos {a : ℝ} (ha : 1 ≤ a) : 0 < base a := by
  unfold base
  have := PhaseClipping.radius_pos
  positivity

theorem rates {p : ℝ} (hp : p < cutoff) : Nonempty (Rates p) := by
  have h₀ : 1/4 < PhaseClipping.radius := by
    unfold PhaseClipping.radius
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  unfold cutoff at hp
  obtain ⟨q,hq,hq'⟩ := exists_between
    (show PhaseClipping.radius < min 1 (1-p) from
      lt_min (PhaseClipping.radius_lt.trans (by norm_num)) (by linarith))
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  have h : 0 < r := by linarith
  let a := 1 + 4/(r-PhaseClipping.radius)
  have he : 0 < r-PhaseClipping.radius := by linarith
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hb : base a < r := by
    unfold base
    rw [← lt_sub_iff_add_lt,(div_lt_iff₀ (by linarith : 0 < a))]
    unfold a
    rw [mul_add,mul_div_cancel₀ _ he.ne']
    linarith
  have hu : 1 < min (q/r) (r/base a) :=
    lt_min ((one_lt_div h).mpr hr') ((one_lt_div (base_pos ha)).mpr hb)
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt 2 hu
  rw [lt_min_iff] at hq'
  exact ⟨⟨a,r,q,c,ha,h₀.le.trans hr.le,by linarith,by linarith,by linarith,
    hc.le.trans (pow_le_pow_left₀ (by linarith) (min_le_left _ _) _),
    hc.le.trans (pow_le_pow_left₀ (by linarith) (min_le_right _ _) _)⟩⟩

theorem improves : 1/2 < cutoff := by
  unfold cutoff
  linarith only [PhaseClipping.radius_lt]

theorem example_rate : 16/25 < cutoff := by
  unfold cutoff PhaseClipping.radius
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end

/-! ## Polynomial trial count and both decay estimates -/

section
variable {p : ℝ} (R : Rates p) (z k : ℕ)
local notation "L" => span k
local notation "K" => (k+1)
local notation "u" => ((z+3)*(span k+1))
local notation "n" => order R.c z k

noncomputable def tries : ℕ := ⌈(1/R.r)^n⌉₊

noncomputable def limit : Polynomial ℕ :=
  ((2*(Polynomial.X+1))^(R.c*(z+3)))^2

noncomputable def enlarged (P : Polynomial ℕ) :=
  P + limit R z * ((Polynomial.X+1)*(P+2)+2)

theorem fits : ∀ᶠ i in atTop, PhaseBudget.Fits i (order R.c z i) := by
  filter_upwards [FreeSet.ready,StableRecords.length R.c z,
    FreeSet.growing.eventually (eventually_ge_atTop (4*R.c*(z+3)))] with i hi ho hg
  have h' : rounds i ≤ amount i := by
    unfold amount
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) (rounds i)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hl := hi.2.1.trans (h'.trans hi.2.2)
  refine ⟨by omega,?_⟩
  have he := Nat.mul_le_mul (show span i+1 ≤ 2*span i by omega) (hg.trans h')
  unfold order
  nlinarith only [he]

theorem count : tries R z k ≤ (limit R z).eval k := by
  have h : 1/R.r ≤ 4 := by
    have := R.hr
    rw [div_le_iff₀ (by linarith : 0 < R.r)]
    linarith
  have hp : tries R z k ≤ 4^n := Nat.ceil_le.mpr
    ((pow_le_pow_left₀ (by have := R.hr; positivity) h _).trans (by norm_cast))
  have ht := StableVertices.trial_limit R.c z k
  refine hp.trans ?_
  simp only [limit,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,mul_comm 2 n,pow_mul]
  exact Nat.pow_le_pow_left ht _

theorem circuit (P : Polynomial ℕ) (hn : n ≤ K) :
    depth n (P.eval k) (tries R z k) ≤ (enlarged R z P).eval k := by
  simp only [enlarged,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_mul,Polynomial.eval_ofNat,depth]
  have := count R z k
  gcongr

theorem trials :
    (2:ℝ)^u ≤ tries R z k * R.q^n ∧
    (tries R z k:ℝ) * (base R.a)^n ≤ 2/((2:ℝ)^u) := by
  have hr : 0 < R.r := by linarith [R.hr]
  have ha := base_pos R.ha
  have hq := R.hq
  have ht : (tries R z k:ℝ) ≤ 2*(1/R.r)^n := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (1/R.r)^n)).le
    have hu : 1 ≤ (1/R.r)^n := one_le_pow₀ ((one_le_div hr).mpr R.h₁)
    unfold tries
    linarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity : 0 ≤ R.q^n))
    rw [← mul_pow,one_div,inv_mul_eq_div,order,pow_mul _ R.c]
    exact pow_le_pow_left₀ (by norm_num) R.up _
  have he : (2:ℝ)^u ≤ (R.r/base R.a)^n := by
    rw [order,pow_mul _ R.c]
    exact pow_le_pow_left₀ (by norm_num) R.down _
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (base R.a)^n)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (by positivity) he)
  rw [mul_assoc,← mul_pow,one_div,inv_mul_eq_div,div_pow,div_pow,div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem target (hk : 3 ≤ K) : 5/((2:ℝ)^u) ≤ 1/(k+1:ℝ)^(z+1) := by
  have h : (k+1:ℝ) ≤ 2^(L+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
  rw [mul_comm (z+3),pow_mul]
  refine le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) h (z+3))) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show z+3 = z+1+2 by omega,pow_add _ (z+1),one_mul,mul_comm 5]
  have hk' : 3 ≤ (k+1:ℝ) := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseVertices
