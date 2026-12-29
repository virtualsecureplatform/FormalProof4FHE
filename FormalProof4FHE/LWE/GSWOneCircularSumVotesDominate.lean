import FormalProof4FHE.LWE.GSWOneCircularSumVotesUniform

/-! # Two bounds on the total testing error after changing the input law -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SumVotes
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open SharedColumn (post)

/-! ## Bounds for a test whose shifted score can grow by a polynomial factor -/

section

variable {x y a b δ C : ℝ}

theorem error (hc : 1 ≤ C) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : |a-x| ≤ δ) (hb : b ≤ C*(y+δ)) (ht : 1-b ≤ C*(1-y+δ)) :
    1 - |a-b| ≤ C*(1-|x-y|+2*δ) := by
  have hp : 0 ≤ δ := (abs_nonneg _).trans ha
  rcases le_total y x with hy|hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have hu := mul_le_mul_of_nonneg_right hc (add_nonneg (sub_nonneg.mpr hx.2) hp)
    nlinarith only [hu,hb,(abs_le.mp ha).1,le_abs_self (a-b)]
  rw [abs_of_nonpos (sub_nonpos.mpr hy)]
  have hu := mul_le_mul_of_nonneg_right hc (add_nonneg hx.1 hp)
  nlinarith only [hu,ht,(abs_le.mp ha).2,neg_le_abs (a-b)]

theorem reverse (hc : 1 ≤ C) (hb' : b ∈ Set.Icc (0:ℝ) 1)
    (ha : |a-x| ≤ δ) (hb : b ≤ C*(y+δ)) (ht : 1-b ≤ C*(1-y+δ)) :
    1 ≤ C*(1-|a-b|+|x-y|+2*δ) := by
  have hp : 0 ≤ C := zero_le_one.trans hc
  rcases le_total b a with hy|hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have hv : 1-y+δ ≤ 1-a+|x-y|+2*δ := by linarith [(abs_le.mp ha).2,le_abs_self (x-y)]
    nlinarith only [ht,mul_le_mul_of_nonneg_left hv hp,mul_le_mul_of_nonneg_right hc hb'.1]
  rw [abs_of_nonpos (sub_nonpos.mpr hy)]
  have hv : y+δ ≤ a+|x-y|+2*δ := by linarith [(abs_le.mp ha).1,neg_le_abs (x-y)]
  nlinarith only [hb,mul_le_mul_of_nonneg_left hv hp,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hb'.2)]

end

/-! ## Testing when the response change can depend on the input -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "src" => IntervalTriangle.source k

/-- Each nonnegative statistic can use a different fixed translation
for the comparison. The changed law is common to all statistics. -/
def Dominated (μ : ProbComp Tr) (C : ℝ) :=
  ∀ f : Tr → ℝ, (∀ X, 0 ≤ f X) →
    ∃ y : Tag, Valid k y ∧ expectation μ f ≤ C * expectation src (fun X ↦ f (X+(0,y)))

noncomputable def gap (μ : ProbComp Tr) (F : Test) := |score src F - score μ F|

theorem score_law (μ : ProbComp Tr) (F : Test) :
    expectation μ (fun X ↦ yes (F X)) = score μ F := by
  rw [score,PartialSearch.event]
  rfl

theorem failure_law (μ : ProbComp Tr) (F : Test) :
    expectation μ (fun X ↦ 1 - yes (F X)) = 1 - score μ F := by
  rw [SquaredBias.expectation_sub,expectation_const,score_law]

theorem bounds {μ : ProbComp Tr} {C δ : ℝ} {r : ℕ} {F : offer}
    (hc : 1 ≤ C) (hd : Dominated k μ C) (hh : Close k r F δ) :
    score μ (votes k r F) ≤ C * (right k r F + δ) ∧
      1 - score μ (votes k r F) ≤ C * (1 - right k r F + δ) := by
  have hc' : 0 ≤ C := zero_le_one.trans hc
  constructor
  · obtain ⟨y,hy,hu⟩ := hd (fun X ↦ yes (votes k r F X)) (fun _ ↦ (VoteCurve.unit _).1)
    change expectation μ _ ≤ C * expectation src (fun X ↦ yes (post y (votes k r F) X)) at hu
    rw [score_law,score_law] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hh.2 y hy)).2]) hc')
  obtain ⟨y,hy,hu⟩ := hd (fun X ↦ 1 - yes (votes k r F X))
    (fun _ ↦ sub_nonneg.mpr (VoteCurve.unit _).2)
  change expectation μ _ ≤ C * expectation src (fun X ↦ 1 - yes (post y (votes k r F) X)) at hu
  rw [failure_law,failure_law] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hh.2 y hy)).1]) hc')

theorem finite {μ : ProbComp Tr} {C δ : ℝ} {r : ℕ} {F : offer}
    (hc : 1 ≤ C) (hd : Dominated k μ C) (hh : Close k r F δ) :
    1-gap k μ (votes k r F) ≤ C*(1-TriangleWeak.outcome k r F+2*δ) ∧
      1 ≤ C*(1-gap k μ (votes k r F)+TriangleWeak.outcome k r F+2*δ) := by
  obtain ⟨hb,ht⟩ := bounds k hc hd hh
  exact ⟨error hc (VoteCurve.unit _) hh.1 hb ht,reverse hc (VoteCurve.unit _) hh.1 hb ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SumVotes
