import FormalProof4FHE.LWE.GSWOneCircularUpperChoiceProjection

/-! # Transferring absolute error through the two ordinary tables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UpperChoice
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
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open GSWQuadraticPreimageGSW
open RepeatedTests (both joint)
open RoundCarry (pack)
open RoundTriangle (fill)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "DType" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k

local notation "z" => 2^(tail k)

local notation "Pair" => RoundCarry.Input m k
local notation "keys" => Bits (m.len k)
local notation "judge" => RoundCarry.observer m k
local notation "uniform" D:arg => score (GSWOneCircular.ideal (native k) (dimension k)
  (publicSamples k)) D
local notation "oracle" => RoundCarry.Input m k → ProbComp Bool
local notation "Wire" => RoundCarry.signals m k

local notation "coins" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2) × Recycle.Table (Recycle.Vec (2^(scale k + atRoot k)) (m.len k))
    (Nat.choose (m.len k) 2)
local notation "cost" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
  (Fintype.card (Recycle.Col (2^(scale k + atRoot k)) (m.len k)))
local notation "shift" D:arg Z:arg => RoundCarry.observer m k D ∘ Z

abbrev Coins := coins
def draw (s : keys) (r₀ : Coins m k) := RoundCarry.view z s r₀.1 r₀.2 false
noncomputable def fee := cost

theorem fee_small : negligible (fun i ↦ ENNReal.ofReal (fee m i)) := by
  refine negligible_of_le ?_ (RoundTriangle.cost_small m)
  intro i
  apply ENNReal.ofReal_le_ofReal
  exact le_add_of_nonneg_left (by
    unfold NativeTriangle.realCost Reduction.loss Recycle.cost
    positivity)

noncomputable def bias (F : oracle) :=
  𝔼 s, |RoundCarry.at_key m k s false F - score ($ᵗ Pair) F|

noncomputable def error (D : DType) (Z : Pair → Pair) (s : keys) (r₀ : Coins m k) :=
  |accept (judge D (Z (draw m k s r₀))) - uniform D|

theorem constant (F : oracle) :
    ChosenCorrection.bias (draw m k) (fun _ ↦ F) = bias m k F := by
  unfold ChosenCorrection.bias bias RoundCarry.at_key draw
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [NativePad.avg_prod]
  simp only [score,Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem finite (hk : ok) (D : DType) {Z : Pair → Pair} (h : Keeps m k Z) :
    (𝔼 s, 𝔼 r₀, error m k D Z s r₀)^2 ≤
      bias m k (both (shift D Z) (shift D Z)) + 2*bias m k (shift D Z) + fee m k := by
  have hv : uniform D ∈ Set.Icc (0:ℝ) 1 := ChosenCorrection.range _
  have hh := ChosenCorrection.absolute (draw m k) (fun _ ↦ shift D Z)
    (fun _ ↦ uniform D) (fun _ ↦ hv)
  rw [constant,constant,Finset.expect_const Finset.univ_nonempty] at hh
  refine hh.trans (add_le_add le_rfl (le_trans ?_ (upper_bound m k)))
  refine Finset.expect_le_expect fun X _ ↦ ?_
  exact (point m k hk D (Z X)).trans_eq (invariant m k h X)

theorem gates (hk : ok) (P Q : Polynomial ℕ) (D : DType) (hd : Mixture S D (P.eval k))
    (Z : Pair → Pair) (hz : Builds Wire (pull Z Wire) (Q.eval k)) :
    Mixture Wire (shift D Z) ((Q + NativeTriangle.budget P).eval k) := by
  rw [Polynomial.eval_add]
  exact NativeCoupled.compose _ hz
    (RoundCarry.full m k (RoundTriangle.efficient m k hk P _ hd))

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperChoice
