import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileMoments

/-! # Concentration on a corrected block of quadratic controls -/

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
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

local notation "D" => depth k
variable (E : LayoutAt depth k) (a : Secret k)

def unusual (x : Secret k × Batch k) : Prop :=
  (D:ℝ)*((k:ℝ)+1) ≤ (margin (errorSign k f E a) x)^2

noncomputable def rate :=
  expectation (freshJoint k) fun x ↦ if unusual k f E a x then (1:ℝ) else 0

theorem rate_nonneg : 0 ≤ rate k f E a := by
  apply Disclosure.Selective.nonneg_mean
  intro x
  split <;> norm_num

theorem depth_pos : 1 ≤ D := by change 0 < (k+1)^2; positivity

theorem tail_bound (d : ℕ) (ε : ℝ) (hp : 0 ≤ ε)
    (hq : biasBound k f E a ε) :
    rate k f E a ≤ (D:ℝ)^(2*d) * ε + ((2*(d:ℝ)+1)^2)^d / ((k:ℝ)+1)^d := by
  have hu : (1:ℝ) ≤ (D:ℝ)*((k:ℝ)+1) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast depth_pos k) (by simp)
  have ht := one_le_pow₀ hu (n := d)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one ht)
  refine le_trans ?_ ((even_bound (freshJoint k) (errorSign k f E a) (sign_unit k f E a) hp hq (depth_pos k) d).trans ?_)
  · rw [rate,← expectation_const_mul]
    apply Span.mono_E
    intro x
    split
    next h =>
      rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) h d
    rw [mul_zero]
    positivity
  rw [mul_add,add_comm]
  refine add_le_add (le_mul_of_one_le_left (by positivity) ht) ?_
  rw [mul_pow,mul_pow (D:ℝ) ((k:ℝ)+1),mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (mul_comm _ _)


open Filter
open scoped Topology

theorem rate_secure (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (L : ∀ j, LayoutAt depth j) (A : ∀ j, Secret j) :
    negligible (fun j ↦ ENNReal.ofReal (rate j (F j) (L j) (A j))) := by
  rw [negligible_ofReal_iff (fun j ↦ rate_nonneg j (F j) (L j) (A j))]
  intro b
  let d := b+1
  let c := ((2*(d:ℝ)+1)^2)^d
  obtain ⟨ε,hp,he,hq⟩ := parity_uniform hl B
  have hu : negligible (fun j ↦ ENNReal.ofReal ((depth j:ℝ)^(2*d) * ε j)) := by
    let P : Polynomial ℕ := (Polynomial.X+1)^2
    have hp' (j : ℕ) : P.eval j = depth j := by
      unfold P
      rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
      rfl
    have hx := scaled (P^(2*d)) he
    simp only [Polynomial.eval_pow,hp',Nat.cast_pow] at hx
    exact hx
  have ht := (negligible_ofReal_iff (fun j ↦ mul_nonneg (by positivity) (hp j))).mp hu b
  have hv : Tendsto (fun j : ℕ ↦ c / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hv
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity)
    (rate_nonneg j _ _ _)) (Eventually.of_forall fun j ↦ ?_) hj
  refine (mul_le_mul_of_nonneg_left (tail_bound j _ (L j) (A j) d _ (hp j) (hq j (F j) (hf j) _ _))
    (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  change (j:ℝ)^b * (c / ((j:ℝ)+1)^(b+1)) ≤ c / ((j:ℝ)+1)
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) b
  convert mul_le_mul_of_nonneg_right hx (by unfold c; positivity : 0 ≤ c * (j+1)) using 1 <;> ring

theorem worst (F : Guess k) :
    ∃ (E : LayoutAt depth k) (a : Secret k), ∀ E' a', rate k F E' a' ≤ rate k F E a := by
  have hpos := (Nat.zero_le _).trans_lt (prime_bounds k).1
  let _ : Nonempty (LayoutAt depth k) := ⟨grid k ⟨0,hpos⟩⟩
  obtain ⟨⟨E,a⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : LayoutAt depth k × Secret k ↦ rate k F p.1 p.2) Finset.univ_nonempty
  exact ⟨E,a,fun E' a' ↦ hm (E',a') (Finset.mem_univ _)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
