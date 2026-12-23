import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileAdaptive

/-! # Two-sided concentration for adaptively selected hidden positions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)

local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost sum_expect)

local notation "D" => depth k
variable (E : LayoutAt depth k) (a : Secret k)


variable (u : Selection k)
local notation "t₀" => ((k:ℝ)+1)

def selectedDistance (s : Secret k) (v : View k) :=
  (Finset.univ.filter fun i : Fin (k+1) ↦
    hiddenBits k E s (u.pick v i) ≠ u.answer v i).card

def atypical (s : Secret k) (X : Batch k) : Prop :=
  t₀^3 ≤ ((t₀ - 2 * selectedDistance k E u s (observed k E a (s,X)))^2)^2

theorem selected_margin (x : Secret k × Batch k) :
    margin (selected k E a u) x =
      t₀ - 2 * selectedDistance k E u x.1 (observed k E a x) := by
  have he (b c : Bool) : sign b * sign c =
      1 - 2 * (if b ≠ c then (1:ℝ) else 0) := by
    cases b <;> cases c <;> norm_num [sign]
  simp only [selectedDistance,margin,selected,he,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]

theorem selected_tail {b : ℕ} (hu : selectionCost k u b) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : testBias k E a ((k+1)*(b+1)+(k+1)*(b+1)+1) δ) (d : ℕ) :
    mass k (atypical k E a u) ≤ t₀^(2*(2*d)) * ((D:ℝ)^(2*(2*d)) * δ) +
      ((2*((2*d:ℕ):ℝ)+1)^2)^(2*d) / t₀^d := by
  have he : mass k (atypical k E a u) = expectation (freshJoint k)
      (fun x ↦ if atypical k E a u x.1 x.2 then (1:ℝ) else 0) := by
    simp only [freshJoint,Span.bind_E,expectation_pure,mass]
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  have hz (i x) : selected k E a u i x * selected k E a u i x = 1 := by
    unfold selected sign
    split_ifs <;> norm_num
  have hm := bounded_even (freshJoint k) (selected k E a u) hz
    (mul_nonneg (by positivity : 0 ≤ (D:ℝ)^(2*(2*d))) hd) (by omega) (2*d)
    (selected_parity k E a u hu hd hb _)
  rw [Nat.cast_add,Nat.cast_one] at hm
  have ht : 1 ≤ (t₀^3)^d := one_le_pow₀ (one_le_pow₀ (by simp))
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one ht)
  refine le_trans ?_ (hm.trans ?_)
  · rw [he,← expectation_const_mul]
    apply Span.mono_E
    intro x
    split
    next h =>
      rw [mul_one,pow_mul,selected_margin]
      exact pow_le_pow_left₀ (by positivity) h d
    rw [mul_zero]
    positivity
  rw [mul_add ((t₀^3)^d),add_comm]
  refine add_le_add (le_mul_of_one_le_left (mul_nonneg (by positivity) (mul_nonneg (by positivity) hd)) ht) ?_
  rw [show (t₀^3)^d = t₀^(2*d)*t₀^d by rw [← pow_mul,← pow_add]; ring,
    mul_assoc, mul_div_cancel₀ _ (by positivity),mul_pow]
  exact le_of_eq (mul_comm _ _)


theorem atypical_nonneg : 0 ≤ mass k (atypical k E a u) := by
  unfold mass
  apply Finset.expect_nonneg
  intro s _
  apply Disclosure.Selective.nonneg_mean
  intro X
  split <;> norm_num

open Filter
open scoped Topology

theorem adaptive_secure (hl : Hard depth) (B : Polynomial ℕ) (U : ∀ j, Selection j)
    (hu : ∀ j, selectionCost j (U j) (B.eval j)) (L : ∀ j, LayoutAt depth j) (A : ∀ j, Secret j) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (atypical j (L j) (A j) (U j)))) := by
  rw [negligible_ofReal_iff (fun j ↦ atypical_nonneg j _ _ _)]
  intro b
  let d := b+1
  let c := ((2*((2*d:ℕ):ℝ)+1)^2)^(2*d)
  let Q := (Polynomial.X+1)*(B+1)
  obtain ⟨ε,hp,he,hq⟩ := test_uniform hl (Q+Q+1)
  simp only [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one] at hq
  have hx : negligible (fun j ↦ ENNReal.ofReal
      (((j:ℝ)+1)^(2*(2*d)) * ((depth j:ℝ)^(2*(2*d)) * ε j))) := by
    let P : Polynomial ℕ := Polynomial.X + 1
    have h := scaled (P^(2*(2*d))) (scaled ((P^2)^(2*(2*d))) he)
    simp only [P,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
    simp only [depth,scale,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact h
  have ht := (negligible_ofReal_iff (fun j ↦ mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (hp j)))).mp hx b
  have hv : Tendsto (fun j : ℕ ↦ c / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hv
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity)
    (atypical_nonneg j _ _ _)) (Eventually.of_forall fun j ↦ ?_) hj
  refine (mul_le_mul_of_nonneg_left (selected_tail j (L j) (A j) (U j) (hu j) (hp j) (hq j _ _) d)
    (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  change (j:ℝ)^b * (c / ((j:ℝ)+1)^(b+1)) ≤ c / ((j:ℝ)+1)
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) b
  convert mul_le_mul_of_nonneg_right hx (by unfold c; positivity : 0 ≤ c * (j+1)) using 1 <;> ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
