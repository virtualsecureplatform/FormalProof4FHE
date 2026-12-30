import FormalProof4FHE.LWE.GSWOneCircularWiderRowSecurity

/-! # Ordinary samples at a shorter logarithmic length -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShortIndex
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open SeedEnvelope (original)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open PrecisionBudget (span)
open FreeSet (index)

/-! ## Shortening the logarithmic length while retaining polynomial scale -/

section
variable (k : ℕ)

def start := 2^(25*span k/28) - 1
local notation "L" => span k
local notation "L₀" => span (start k)
local notation "R" => rounds k
local notation "R₀" => rounds (start k)

theorem successor : start k + 1 = 2^(25*L/28) :=
  Nat.sub_add_cancel (show 1 ≤ 2^(25*L/28) from Nat.succ_le_of_lt (by positivity))

theorem span_eq : L₀ = 25*L/28 := by
  change Nat.log 2 (start k + 1) = _
  rw [successor,Nat.log_pow (by decide : 1 < 2)]

theorem le : start k ≤ k := by
  apply Nat.le_of_succ_le_succ
  change start k + 1 ≤ k + 1
  rw [successor]
  exact (Nat.pow_le_pow_right (by decide) (show 25*L/28 ≤ L by omega)).trans
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero k))

theorem log_bound : R ≤ L := Nat.log_le_self _ _

theorem coarse (hr : 5000 ≤ R) :
    892*L ≤ 1000*L₀ ∧ 1000*L₀ ≤ 893*L ∧ R ≤ R₀+1 ∧ R₀ ≤ R := by
  have h := log_bound k
  have ht := span_eq k
  refine ⟨by omega,by omega,?_,Nat.log_mono_right (show L₀ ≤ L by omega)⟩
  have hh : 2^R ≤ L := Nat.pow_log_le_self _ (by omega)
  have hp : 2^(R-1) ≤ L₀ := by
    have hx : 2^R = 2^(R-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have hb : R-1 ≤ R₀ := Nat.le_log_of_pow_le (by decide) hp
  omega

theorem outer (hr : 5000 ≤ R) : k+1 ≤ (start k+1)^2 := by
  have h := log_bound k
  have ht : k+1 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [successor,← pow_mul]
  exact ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

end

/-! ## Width and dimension at the shorter index -/

section
variable (k : ℕ)
local notation "L" => span k
local notation "L₀" => span (start k)
local notation "R" => rounds k
local notation "R₀" => rounds (start k)
local notation "w" => width (FreeSet.index k)
local notation "w₀" => width (FreeSet.index (start k))
local notation "d" => aux k
local notation "u" => aux (start k)

theorem accurate (hr : 4000 ≤ R) : 1000*w ≤ 1001*(L*R) := by
  have hh := log_bound k
  have hj : 4000 ≤ FreeSet.index k :=
    Nat.le_sqrt.mpr (Nat.mul_le_mul (hr.trans hh) hr)
  have he : 1000*(FreeSet.index k+1)^2 ≤ 1001*(FreeSet.index k * FreeSet.index k) := by
    nlinarith [Nat.mul_le_mul_right (FreeSet.index k) hj]
  exact he.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _))

theorem widths (hr : 5000 ≤ R) : 89*w ≤ 100*w₀ ∧ 10*w₀ ≤ 9*w := by
  obtain ⟨hl,hh,ha,hb⟩ := coarse k hr
  have hw := accurate k (by omega)
  have hw' := accurate (start k) (by omega)
  have hr' : 999*R ≤ 1000*R₀ := by omega
  have hp : 892*999*(L*R) ≤ 1000*1000*(L₀*R₀) := by
    nlinarith only [Nat.mul_le_mul hl hr']
  have hq : 1000*(L₀*R₀) ≤ 893*(L*R) := by
    nlinarith only [Nat.mul_le_mul hh hb]
  have ha := FreeSet.below k
  have hb := FreeSet.below (start k)
  omega

theorem count_bits (hr : 5000 ≤ R) : 10*u ≤ 9*d := by
  have he := Nat.mul_le_mul (coarse k hr).2.2.2 (widths k hr).2
  unfold aux
  nlinarith only [he]

def first := d - u

theorem add (hr : 5000 ≤ R) : first k + u = d :=
  Nat.sub_add_cancel (by have := count_bits k hr; omega)

theorem tenth (hr : 5000 ≤ R) : d ≤ 10*first k := by
  have hh := add k hr
  have he := count_bits k hr
  omega

end

/-! ## Enough ordinary samples and gates at the chosen index -/

section
variable (k : ℕ)
local notation "L" => span k
local notation "L₀" => span (start k)
local notation "R" => rounds k
local notation "d" => aux k
local notation "J" => start k + 1

theorem dimension_bound (hr : 5000 ≤ R) : d ≤ dimension (start k) := by
  have h := log_bound k
  have he : L₀ ≤ start k := Nat.le_of_lt_succ (Nat.log_lt_self _ (Nat.succ_ne_zero _))
  have hp := (coarse k hr).1
  have hl : L ≤ 2*J := by omega
  have hh : 8 ≤ J := by omega
  rw [dim_formula]
  calc
    d ≤ 2*R*(4*(L*R)) := Nat.mul_le_mul_left _ (FreeSet.above k (by omega))
    _ ≤ 2*(2*J)*(4*((2*J)*(2*J))) := by gcongr <;> omega
    _ = 64*J^3 := by ring
    _ ≤ 2*J^2*J^3 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

theorem samples (hr : 5000 ≤ R) : d*d ≤ count (start k) := by
  have h := AnchoredHint.room _ _ (dimension_bound k hr)
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.add_mul,one_mul] at h
  by_cases hd : d = 0
  · simp [hd]
  omega

theorem smaller : count (start k) ≤ count k := by
  unfold count
  rw [← rowPolynomial_eval,← rowPolynomial_eval]
  exact Mini.Remix.poly_mono _ (le k)

noncomputable def budget (P : Polynomial ℕ) :=
  P.comp ((Polynomial.X+1)^2)

theorem gate (hr : 5000 ≤ R) (P : Polynomial ℕ) :
    P.eval k ≤ (budget P).eval (start k) := by
  rw [budget,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one]
  exact Mini.Remix.poly_mono _ ((Nat.le_succ k).trans (outer k hr))

end

/-! ## Transporting negligible bounds to the original parameter -/

section
variable (k : ℕ)
local notation "L₀" => span (start k)
local notation "R" => rounds k
local notation "J" => start k + 1

theorem large : ∀ᶠ i in atTop, 5000 ≤ rounds i :=
  FreeSet.growing.eventually (eventually_ge_atTop _)

theorem cube (hr : 5000 ≤ R) : k ≤ (start k)^3 := by
  have h := log_bound k
  have he : L₀ ≤ start k := Nat.le_of_lt_succ (Nat.log_lt_self _ (Nat.succ_ne_zero _))
  have hp := (coarse k hr).1
  have hm : 4 ≤ start k := by omega
  refine (Nat.le_succ k).trans ((outer k hr).trans ?_)
  calc
    J^2 ≤ (2 * start k)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4 * (start k)^2 := by ring
    _ ≤ start k * (start k)^2 := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

theorem grows : Tendsto start atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [large,eventually_ge_atTop (b^3)] with i hi hb
  by_contra! hx
  exact (Nat.pow_lt_pow_left hx (by decide : 3 ≠ 0)).not_ge (hb.trans (cube i hi))

theorem preserve {f : ℕ → ℝ≥0∞} (hf : negligible f) :
    negligible (fun i ↦ f (start i)) := by
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hf (3*n)).comp grows) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [large] with i hi
  simp only [Function.comp_apply,pow_mul]
  have he : (i : ℝ≥0∞) ≤ (start i : ℝ≥0∞)^3 := by exact_mod_cast cube i hi
  gcongr

end

end FormalProof4FHE.LWE.GSWOneCircular.ShortIndex
