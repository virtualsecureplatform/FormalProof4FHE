import FormalProof4FHE.LWE.GSWOneCircularSeedSubsetComparison

/-! # How many retained columns suffice for the fresh key comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows)
open RoundTriangle (Report maskWidth tail)
open VectorOnly (useRange)

open GSWQuadraticPreimageGSW
open TableSeed (penalty)
open Recycle (mix)
open UpperChoice (Coins)
open ResidueChoice (rateGood)

/-! ## Column count for a negligible statistical bound -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
local notation "M" => count k
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "b" => scale k + atRoot k + tail k
local notation "V" => Recycle.Vec (2^(scale k+atRoot k)) (m.len k)
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)
local notation "rate" => (count k : ℝ) * (1/2:ℝ)^(tail k)

local notation "lower" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "cost" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
  (Fintype.card (Recycle.Col (2^(scale k + atRoot k)) (m.len k)))

variable {R L : ℕ}
local notation "priceR" G:arg => Recycle.cost R (count k) (Fintype.card G)

def needed := r * (d+1) + 2*e

theorem room (hk : ok) : needed m k ≤ T := by
  have ht := NativeTriangle.larger_margin k hk (m.lower k hk)
  have hl : e ≤ k := by
    rw [RoundTriangle.twice] at hk
    omega
  rw [← pow_mul,← pow_add] at ht
  apply le_trans («b» := r*(d+1)+2*k) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht

theorem single {x : ℕ} (hx : x ≤ v^(d+1)) (hr : needed m k ≤ R) :
    Recycle.cost R M x ≤ rate := by
  have hh : x * 2^(2*e) ≤ 2^R := by
    refine (Nat.mul_le_mul_right _ hx).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hr
  have hu : (x:ℝ) * (2:ℝ)^(2*e) ≤ 2^R := by exact_mod_cast hh
  unfold Recycle.cost
  refine mul_le_mul_of_nonneg_left ((div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans ?_)
    (Nat.cast_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 1 / (2 : ℝ) ^ (2 * e) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul] using hu
    _ = _ := by rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm e 2]

theorem rates (hr : needed m k ≤ R) : priceR H ≤ rate ∧ priceR V ≤ rate := by
  constructor
  · refine single m k ?_ hr
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
  refine single m k ?_ hr
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def margin := rate

theorem small : negligible (fun i ↦ ENNReal.ofReal (margin i)) := by
  have h := scaled rowPolynomial RoundTriangle.tail_small
  simpa only [margin,rowPolynomial_eval] using h

end

/-! ## Applying a subset of retained columns to the full fresh key -/

section

variable (m : DimFamily) (k : ℕ)
local notation "T" => Nat.choose (m.len k) 2
local notation "N" => dimension k
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "C" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
local notation "V" => Recycle.Vec (2^(scale k+atRoot k)) (m.len k)
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)

local notation "Pair" => RoundCarry.Input m k
local notation "eta" => RoundTriangle.cost m k

local notation "cost" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
  (Fintype.card (Recycle.Col (2^(scale k + atRoot k)) (m.len k)))

local notation "hi" => RoundTriangle.wires (2^(scale k + atRoot k)) (2^(scale k + atRoot k)) (m.len k)
  (scale k+atRoot k) (scale k+atRoot k)

variable {R L : ℕ}
local notation "pick" => (Fin R ⊕ Fin L) ≃ Fin (Nat.choose (m.len k) 2)
local notation "costZ" Z:arg => ResidueChoice.realCost m k Z

def Usable (Z : Pair → Pair) : Prop :=
  ∃ R L : ℕ, needed m k ≤ R ∧
    ∃ (P Q : (Fin R ⊕ Fin L) ≃ Fin T), KeepsMask m k P Z ∧ KeepsJoint m k Q Z

theorem charges {Z : Pair → Pair} (hz : Usable m k Z) :
    ResidueChoice.fairCost m k Z ≤ margin k ∧ costZ Z ≤ eta + margin k := by
  obtain ⟨R,L,hr,P,Q,hp,hq⟩ := hz
  obtain ⟨hc,hv⟩ := rates m k hr
  refine ⟨(augment m k hq).trans hc,(extract m k hp).trans ?_⟩
  unfold RoundTriangle.cost NativeTriangle.realCost margin
  have h₀ : 0 ≤ C (Fintype.card V) := by unfold Recycle.cost; positivity
  have h₁ : 0 ≤ C (Fintype.card H) := by unfold Recycle.cost; positivity
  linarith only [hv,h₀,h₁]

theorem enough {P : pick} {Z : Pair → Pair} (hr : needed m k ≤ R) (hz : Retains m k P Z) :
    Usable m k Z :=
  ⟨R,L,hr,P,P,keep m k hz⟩

end

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "wire" i:arg => RoundCarry.signals (useRange u) i

local notation "change" i:arg => RoundCarry.Input (useRange u) i → RoundCarry.Input (useRange u) i

theorem sufficient (hl : Hard u.dim) (N Q : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : I → change i),
      (∀ j, Builds (wire i) (pull (Z j) (wire i)) (Q.eval i)) ∧ (∀ j, Usable f i (Z j)) ∧
      1 ≤ ((N.eval i:ℕ):ℝ) * (𝔼 j, rateGood f i (Z j))) : Circular := by
  refine ResidueChoice.general u hl N Q margin (fun i ↦ RoundTriangle.cost f i + margin i)
    small (negligible_ofReal_add (RoundTriangle.cost_small f) small) ?_
  filter_upwards [h] with i hi
  obtain ⟨I,hI,hN,Z,hz,hr,ht⟩ := hi
  exact ⟨I,hI,hN,Z,hz,
    Finset.expect_le Finset.univ_nonempty (fun j _ ↦ (charges f i (hr j)).1),
    Finset.expect_le Finset.univ_nonempty (fun j _ ↦ (charges f i (hr j)).2),ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
