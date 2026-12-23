import FormalProof4FHE.LWE.GSWOneCircularStoredParityLeakage

/-! # One-sided bounds on candidate verification from summaries of the other rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Cover
open GSWSelfKey Prediction GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Digits.Exterior (Test effect side)
open Leakage (Summary model guess signal)
open scoped Classical

variable (k : ℕ) (C : Summary k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "j₀" => Swap.first k
local notation "avg" => Conditional.mean k
local notation "p" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Noise.prob (fresh k)

noncomputable def rate (z : R) :=
  𝔼 s, avg (fun x ↦ 𝔼 B : AType, ∑ u, p u * model k C (side k s x) B
    ((binaryEmbed s ᵥ* B) j₀ + z + u))

theorem difference : rate k C (Exterior.delta k) - rate k C 0 = 𝔼 s, Leakage.signal k C s := by
  simp only [rate,Leakage.linear,effect,
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.gap,
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.pos,
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Noise.blur,
    Conditional.mean,Finset.expect_sub_distrib,mul_sub,Finset.sum_sub_distrib]

theorem estimate (hk : 1 ≤ k) :
    rate k C 0 ≤ rate k C (Exterior.delta k) + Real.sqrt ((2:ℝ)^k * guess k C) := by
  have h := Real.le_sqrt_of_sq_le (show |𝔼 s, Leakage.signal k C s|^2 ≤ (2:ℝ)^k * guess k C by
    rw [sq_abs]; exact Leakage.entropy k C hk)
  rw [← difference] at h
  linarith [(abs_le.mp h).1]

noncomputable def silent : Summary k where
  Label := Unit
  encode := fun _ _ ↦ 1
  positive := by simp
  normalized := by simp
  read := fun _ _ _ ↦ 0
  bounded := by simp

theorem silent_rate (z : R) : rate k (silent k) z = 0 := by
  simp [rate,model,silent,Conditional.mean]

theorem cheap : (2:ℝ)^k * guess k (silent k) ≤ (1/2:ℝ)^k := by
  apply Leakage.label_cost
  have h : k+k ≤ N := by
    unfold dimension RecursiveFeatureBootstrapParameters.dimension
      RecursiveFeaturePublicKeyParameters.dimension binaryDimension scale
    have ht : k+1 ≤ (k+1)^5 := Nat.le_self_pow (by decide) _
    omega
  change Fintype.card Unit * 2^(k+k) ≤ 2^N
  rw [Fintype.card_unit,one_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

variable (F : ∀ j, Guess j)
local notation "V" => verifier (fun j x ↦ pure (F j x)) k

noncomputable def accept := Sketch.accept (K >>= V)

theorem dominates : wins k (F k) ≤ accept k F :=
  StoredParity.real_le (fresh k) (native k) (publicSamples k) (wideRadius k)
    (fun x ↦ pure (F k x)) (fresh_bound k)

theorem upper (hk : 2 ≤ k) : accept k F ≤ PublicBit.gap k V + (1/2:ℝ)^k := by
  have h := PublicBit.false_positive k F hk
  unfold accept Sketch.accept PublicBit.gap ProbComp.boolDistAdvantage
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl h)

def Covered : Prop :=
  ∀ (B : Polynomial ℕ) (A : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun x ↦ A j x i} (B.eval j)) →
    ∃ (T : ∀ j, Summary j) (ε : ℕ → ℝ),
      (∀ᶠ j in Filter.atTop, accept j A ≤ rate j (T j) 0 + ε j) ∧
      negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (rate j (T j) (Exterior.delta j))) ∧
      negligible (fun j ↦ ENNReal.ofReal ((2:ℝ)^j * guess j (T j)))

theorem necessary (hl : Hard dimension) (hc : Circular) : Covered := by
  intro B A ha
  have hv := (PublicBit.circular_iff hl).mp hc _ _ (verification B A ha)
  refine ⟨silent,fun j ↦ accept j A,?_,?_,?_,?_⟩
  · simp [silent_rate]
  · refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hv
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 2] with j hj
    exact ENNReal.ofReal_le_ofReal (upper j A hj)
  · simp only [silent_rate,ENNReal.ofReal_zero]
    exact negligible_zero
  · exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (cheap j))
      DiscreteGaussianTail.half_pow_negligible

theorem sufficient (h : Covered) : OneWay := by
  intro B A ha
  obtain ⟨T,ε,ht,he,hf,hg⟩ := h B A ha
  have hs := Leakage.root_decay T hg
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hf hs) he)
  filter_upwards [ht,Filter.eventually_ge_atTop 1] with j hj hj'
  exact ENNReal.ofReal_le_ofReal (((dominates j A).trans hj).trans
    (add_le_add (estimate j (T j) hj') le_rfl))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Covered :=
  ⟨necessary hl,fun h ↦ circular_of_oneWay hl (sufficient h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Cover
