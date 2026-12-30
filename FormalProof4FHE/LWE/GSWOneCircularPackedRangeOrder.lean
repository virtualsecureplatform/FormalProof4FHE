import FormalProof4FHE.LWE.GSWOneCircularPackedBlendPacking

/-! # Packings with superlinear pair support -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedRange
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
open FreeSet (rounds)
open PrecisionBudget (span)
open NativeTriangle (per)

open CliquePacking (blockSize)

open PackedBlend (draws steps)
open PackingDegree (divisor)
open Switch.Slice.Partial.Graph.Owners.Combined.Active renaming size_eq → dimension_eq

/-! ## Choosing the number of independent selections -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "v₀" => Nat.sqrt (span k)
local notation "C₀" => divisor k

def scale := 16 * v₀ * C₀
def parameter := K^5 / scale k
def capacity := reach (parameter k)
def blocks := draws (parameter k)
local notation "t₀" => parameter k

def Ready := 1 ≤ L ∧ 1 ≤ scale k ∧ scale k ≤ K ∧ CliquePacking.Ready k

theorem upper : t₀ ≤ K^5 := Nat.div_le_self _ _

theorem lower (h : Ready k) : K^4 ≤ t₀ := by
  rw [parameter,Nat.le_div_iff_mul_le h.2.1]
  exact (Nat.mul_le_mul_left _ h.2.2.1).trans_eq (pow_succ K 4).symm

theorem sqrt_pos (h : 1 ≤ L) : 1 ≤ v₀ := by
  have he := Nat.lt_succ_sqrt L
  by_contra! ht
  rw [show v₀ = 0 by omega] at he
  omega

theorem length (h : 1 ≤ L) : steps t₀ ≤ (16*v₀)^2 := by
  have hl : Nat.log 2 t₀ ≤ (L+1)*5 := by
    have hi : K ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    have hh := Nat.log_mono_right (b := 2) ((upper k).trans (Nat.pow_le_pow_left hi 5))
    rwa [← pow_mul,Nat.log_pow (by decide)] at hh
  have hv := sqrt_pos k h
  have hh : L + 1 ≤ (2*v₀)^2 := by
    refine (Nat.succ_le_of_lt (Nat.lt_succ_sqrt L)).trans ?_
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have he : 1 ≤ v₀^2 := Nat.one_le_pow _ _ hv
  unfold steps
  nlinarith only [hl,hh,he]

theorem enough (h : Ready k) : 2 ≤ t₀ := by
  refine le_trans ?_ (lower k h)
  have he : 2 ≤ K := by
    have hl := h.1
    unfold span at hl
    have hh := Nat.log_lt_self 2 (show K ≠ 0 by omega)
    omega
  exact he.trans (Nat.le_self_pow (by decide) _)

theorem allowance (h : Ready k) : CliquePacking.Fits k (blocks k) := by
  apply CliquePacking.available k h.2.2.2
  calc
    _ = t₀^2 * steps t₀ * (8 * (blockSize k)^3) := by unfold blocks draws; ring
    _ ≤ t₀^2 * (16*v₀)^2 * C₀^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (length k h.1)) (PackingDegree.square k)
    _ = (t₀ * scale k)^2 := by unfold scale; ring
    _ ≤ (K^5)^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
    _ = _ := by rw [← pow_mul]

theorem span_le (h : Ready k) : L * 4 ≤ Nat.log 2 t₀ := by
  refine Nat.le_log_of_pow_le (by decide) ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _).trans (lower k h)

theorem room (h : Ready k) {r : ℕ} (hr : r * (8*C₀) ≤ K^5 * v₀) :
    r ≤ capacity k := by
  have ht : K^5 ≤ 2*t₀*scale k := by
    have h₁ := enough k h
    have ha : K^5 < (t₀+1)*scale k := by
      rw [add_mul,one_mul]
      have hm := Nat.mod_lt (K^5) h.2.1
      have hj := Nat.div_add_mod (K^5) (scale k)
      unfold parameter
      rw [mul_comm]
      omega
    exact ha.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hv := sqrt_pos k h.1
  have hc : 0 < C₀ := Nat.pos_of_mul_pos_left h.2.1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*C₀ by positivity)
  calc
    _ ≤ K^5 * v₀ := hr
    _ ≤ 2*t₀*scale k * v₀ := Nat.mul_le_mul_right _ ht
    _ = t₀ * (v₀ * v₀ * 4) * (8*C₀) := by unfold scale; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ (Nat.sqrt_le L)).trans (span_le k h)))

end

/-! ## Superlinear numbers of ordered pairs per summand -/

section

theorem overhead (b p : ℕ) : ∀ᶠ i in atTop, (b * divisor i)^p ≤ span i := by
  filter_upwards [FreeSet.growing.eventually
    (eventually_polynomial_lt ((Polynomial.C b * (4096 * Polynomial.X^5))^p)),
      FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have hh : span i ≠ 0 := by
    intro h
    simp [rounds,h] at hr
  have ht : Nat.log 2 (rounds i)+1 ≤ rounds i := Nat.log_lt_self 2 (by omega)
  calc
    _ ≤ (b * (4096 * (rounds i)^3 * (rounds i)^2))^p := by unfold divisor; gcongr
    _ = (b * (4096 * (rounds i)^5))^p := by ring
    _ ≤ 2^(rounds i) := by
      simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
        Polynomial.eval_pow,Polynomial.eval_X] using hi.le
    _ ≤ _ := Nat.pow_log_le_self 2 hh

theorem ready : ∀ᶠ i in atTop, Ready i := by
  have ht : Tendsto span atTop atTop := by
    refine tendsto_atTop.2 fun c ↦ ?_
    filter_upwards [eventually_ge_atTop (2^c)] with i hi
    exact Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.le_succ i))
  filter_upwards [ht.eventually (eventually_polynomial_lt (16*Polynomial.X*Polynomial.X)),
      ht.eventually (eventually_ge_atTop 1),FreeSet.ready,PackingDegree.small 1,
      CliquePacking.ready] with i h hl hr hc hp
  rw [one_mul] at hc
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] at h
  have he := sqrt_pos i hl
  have hf : 0 < divisor i := by
    have := hr.2.1
    unfold divisor
    positivity
  refine ⟨hl,by change 0 < scale i; unfold scale; positivity,?_,hp⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)) hc).trans
    (h.le.trans (Nat.pow_log_le_self _ (Nat.succ_ne_zero i)))

theorem many {r : ℕ → ℕ} (p : ℕ)
    (hr : ∀ᶠ i in atTop, r i ^ (2*(p+1)) ≤ (span i)^p) :
    ∀ᶠ i in atTop, dimension i * r i ≤ capacity i := by
  filter_upwards [ready,overhead 16 (2*(p+1)),hr] with i hi hh he
  have hp : 16 * divisor i * r i ≤ Nat.sqrt (span i) := by
    rw [Nat.le_sqrt,← sq]
    apply le_of_pow_le_pow_left₀ (show p+1 ≠ 0 by omega) (Nat.zero_le _)
    rw [← pow_mul,mul_pow,pow_succ (span i) p,mul_comm ((span i)^p)]
    exact Nat.mul_le_mul hh he
  apply room i hi
  rw [dimension_eq]
  calc
    _ = (i+1)^5 * (16 * divisor i * r i) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem linear (c : ℕ) : ∀ᶠ i in atTop, dimension i * c ≤ capacity i := by
  filter_upwards [ready,overhead (16*c) 2] with i hi hh
  have hp : (16*c) * divisor i ≤ Nat.sqrt (span i) := Nat.le_sqrt.mpr (by rwa [sq] at hh)
  apply room i hi
  rw [dimension_eq]
  calc
    _ = (i+1)^5 * (16*c*divisor i) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedRange
