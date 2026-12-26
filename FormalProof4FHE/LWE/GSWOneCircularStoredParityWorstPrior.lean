import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstShrink

/-! # Hardness on a chosen distribution of hidden secrets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)


local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable {r : ℕ → ℕ} (e : LayoutAt r k) (b : Bits (dimension k - r k))
local notation "Ext" => Masks (modulus k) (dimension k - r k) M
local notation "L" => HalfAt r k


variable (μ : ProbComp (Bits (r k)))

theorem choose_mask (c : ℝ) (h : ∀ t, c ≤ score k f t) :
    ∃ B : Ext, c ≤ expectation μ (innerScore k e (shrinkKey k f e b B)) := by
  let H := fun s B ↦ innerScore k e (shrinkKey k f e b B) s
  let val := fun B ↦ expectation μ (fun s ↦ H s B)
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ val Finset.univ_nonempty
  refine ⟨B,le_trans ?_ (b := expectation ($ᵗ Ext) val) ?_⟩
  · unfold val
    rw [← Correction.Affine.Rigidity.Public.swap μ ($ᵗ Ext) H]
    conv_lhs => rw [← expectation_const μ c]
    apply Span.mono_E
    intro s
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact (h _).trans (shrink_success k f e b s)
  change expectation _ val ≤ val B
  conv_rhs => rw [← expectation_const ($ᵗ Ext) (val B)]
  exact Span.mono_E _ (fun u ↦ hb u (Finset.mem_univ _))

open Filter
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled eventually_small)

/-- The layout and prior may be chosen separately for each circuit budget.
The decoder may depend on both, but receives only the inner batch. -/
def HardPrior : Prop :=
  ∀ P : Polynomial ℕ, ∃ (r : ℕ → ℕ) (E : ∀ j, LayoutAt r j)
      (μ : ∀ j, ProbComp (Bits (r j))),
    ∀ D : ∀ j, Decoder r j, (∀ j, innerFits j (D j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (expectation (μ j) (innerScore j (E j) (D j))))

attribute [local irreducible] score in
theorem prior_of_failure (hc : ¬OneWay) :
    ∃ (P : Polynomial ℕ) (d : ℕ), ∃ᶠ j : ℕ in atTop,
      ∀ (r : ℕ → ℕ) (E : LayoutAt r j) (μ : ProbComp (Bits (r j))),
      ∃ D : Decoder r j, innerFits j D (P.eval j) ∧
        1 ≤ ((j:ℝ)+1)^d * expectation μ (innerScore j E D) := by
  obtain ⟨B,F,d,hf,hu⟩ := universal_of_failure hc
  refine ⟨budget B,d,hu.mono ?_⟩
  intro j hj r E ν
  let t : Bits (dimension j - r j) := fun _ ↦ false
  have hw : 0 < ((j:ℝ)+1)^d := by positivity
  have h (s) : 1 / ((j:ℝ)+1)^d ≤ score j (F j) s := by
    rw [div_le_iff₀ hw,mul_comm]
    exact (hj s).le
  obtain ⟨B₀,hb⟩ := choose_mask j (F j) E t ν _ h
  refine ⟨_,shrink_size j (F j) E t B₀ B (hf j),?_⟩
  rwa [div_le_iff₀ hw,mul_comm] at hb

theorem oneWay_of_prior (hp : HardPrior) : OneWay := by
  by_contra hc
  obtain ⟨P,d,hu⟩ := prior_of_failure hc
  obtain ⟨r,E,ν,h⟩ := hp P
  have he (j) : ∃ D : Decoder r j, innerFits j D (P.eval j) ∧
      ((∃ D : Decoder r j, innerFits j D (P.eval j) ∧
        1 ≤ ((j:ℝ)+1)^d * expectation (ν j) (innerScore j (E j) D)) →
        1 ≤ ((j:ℝ)+1)^d * expectation (ν j) (innerScore j (E j) D)) := by
    by_cases ht : ∃ D : Decoder r j, innerFits j D (P.eval j) ∧
        1 ≤ ((j:ℝ)+1)^d * expectation (ν j) (innerScore j (E j) D)
    · obtain ⟨D,hd,hb⟩ := ht
      exact ⟨D,hd,fun _ ↦ hb⟩
    exact ⟨fun _ _ ↦ false,fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _),
      fun hn ↦ (ht hn).elim⟩
  choose D hd hh using he
  obtain ⟨j,hj,hs⟩ := (hu.and_eventually
    (eventually_small (scaled ((Polynomial.X+1)^d) (h D hd)))).exists
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hs
  exact hs.not_ge (hh j (hj r (E j) (ν j)))

theorem circular_of_prior (hl : Hard dimension) (hp : HardPrior) : Circular :=
  (circular_iff_oneWay hl).mpr (oneWay_of_prior hp)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
