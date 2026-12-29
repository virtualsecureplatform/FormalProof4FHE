import FormalProof4FHE.LWE.GSWOneCircularTriangleShuffleAction

/-! # Unconditional concentration on one triangular table at each stored score -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleShuffle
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
open IntervalTriangle (observer)
open ShiftSecret (move)
open SignedError (turn signs)
open FirstMask (draw)
open TriangleCenter (center yes)
open Parity (combine)

/-! ## Concentration at the genuine and ideal stored scores after a public reindexing -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool

def reader (F : offer) : Test :=
  OrderRank.chooseTest ($ᵗ Ks) fun r ↦ observer k F ∘ shuffle b r

noncomputable def budget (P : Polynomial ℕ) :=
  ShiftSecret.budget (FirstMask.budget (NativeTriangle.budget P))

theorem efficient (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture (IntervalTriangle.signals k) (reader k F) ((budget P).eval k) := by
  unfold reader budget
  apply OrderRank.choose_size
  intro r
  have h₁ := IntervalTriangle.efficient k P F hf
  have h₂ := SignedError.build k (NativeTriangle.budget P) (cut r) (offset b r) h₁
  have h₃ := ShiftSecret.build k (FirstMask.budget (NativeTriangle.budget P)) r h₂
  have hh : observer k F ∘ shuffle b r =
      (observer k F ∘ turn (cut r) (offset b r)) ∘ move r := rfl
  rw [hh]
  exact h₃

theorem formula (F : offer) (X : Tr) :
    yes (reader k F X) = 𝔼 r : Ks, yes (observer k F (shuffle b r X)) := by
  simp only [reader,OrderRank.chooseTest,Function.comp_apply,TriangleCenter.yes,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem ideal (F : offer) :
    (𝔼 X : Tr, |yes (reader k F X) - score fair F|) ≤ cost := by
  have he (X : Tr) :
      |yes (reader k F X) - score fair F| ≤
        𝔼 r : Ks, |yes (observer k F (shuffle b r X)) - score fair F| := by
    rw [formula]
    refine le_trans ?_ (Finset.abs_expect_le _ _)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  refine le_trans (Finset.expect_le_expect fun X _ ↦ he X) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (TriangleCenter.fair_bound k F)
  exact Fintype.expect_equiv (shuffle b r) _ _ fun _ ↦ rfl

theorem real (he : B ≤ v) (F : offer) (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) :
    (𝔼 A : As, |yes (reader k F (draw s (f + Triangle.signal b s) A)) -
      score honest F|) ≤ cost := by
  have ht : (𝔼 r : Ks, center k F (combine s r)) = score honest F := by
    rw [← TriangleCenter.mean]
    apply Fintype.expect_equiv (Parity.flipBy s)
    intro r
    rfl
  let X (A : As) := draw s (f + Triangle.signal b s) A
  have hx (A : As) :
      |yes (reader k F (X A)) - score honest F| ≤
        𝔼 r : Ks, |yes (observer k F (shuffle b r (X A))) - center k F (combine s r)| := by
    rw [formula,← ht,← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine le_trans (Finset.expect_le_expect fun A _ ↦ hx A) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (TriangleCenter.honest_bound k he F (combine s r)
    (signs (cut r) f) (fun i ↦ (error r f i).le.trans (hf i)))
  refine Fintype.expect_equiv (masks b r) _ _ fun A ↦ ?_
  unfold X
  rw [apply_draw]

end

/-! ## A single randomized reader with two unconditional concentration bounds -/

section

variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "R" => ZMod (modulus (FreeSet.index k))

theorem upper {X : Type} [Fintype X] (μ : ProbComp X) (f : X → ℝ) {c : ℝ}
    (hn : ∀ x, 0 ≤ f x) (h : ∀ x ∈ support μ, f x ≤ c) : expectation μ f ≤ c := by
  have hh := NativeBias.iid_average μ f (fun _ ↦ 0) (D := c) fun x hx ↦ by
    rw [sub_zero,abs_of_nonneg (hn x)]
    exact h x hx
  rw [expectation_const,sub_zero] at hh
  exact (le_abs_self _).trans hh

noncomputable def value (F : offer) (X : Tr) := yes (reader k F X)

theorem actual (he : B ≤ v) (F : offer) (χ : ProbComp R)
    (hc : SignedError.Bounded k χ) :
    (expectation (Triangle.source b χ d) fun X ↦ |value k F X - score honest F|) ≤ cost := by
  simp only [Triangle.source,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  refine upper _ _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (fun f h ↦ ?_)
  refine le_trans (le_of_eq ?_) (real k he F s f (fun i ↦
    hc _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i)))
  exact Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl

theorem source (he : B ≤ v) (F : offer) :
    (expectation (IntervalTriangle.source k) fun X ↦ |value k F X - score honest F|) ≤ cost :=
  actual k he F _ (narrow_support_bound J)

theorem reference (F : offer) :
    (expectation ($ᵗ Tr) fun X ↦ |value k F X - score fair F|) ≤ cost := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact ideal k F

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleShuffle
