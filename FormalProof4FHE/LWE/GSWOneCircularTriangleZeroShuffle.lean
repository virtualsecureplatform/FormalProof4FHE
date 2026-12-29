import FormalProof4FHE.LWE.GSWOneCircularTriangleZeroGates

/-! # Concentration at the zero score after a public change of secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleZero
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
open FormalProof4FHE.BlockBinary

section

variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "S" => StoredParity.Circuit.wires k

open FirstMask (draw)
open Parity (combine)

def reader (F : offer) : Test :=
  OrderRank.chooseTest ($ᵗ Ks) fun r ↦ read k F ∘ ShiftSecret.move r

noncomputable def budget (P : Polynomial ℕ) := ShiftSecret.budget (NativeTriangle.budget P)

theorem efficient (P : Polynomial ℕ) (F : offer) (hf : Mixture S F (P.eval k)) :
    Mixture (IntervalTriangle.signals k) (reader k F) ((budget P).eval k) := by
  apply OrderRank.choose_size
  exact fun r ↦ ShiftSecret.build k (NativeTriangle.budget P) r (read_size k P F hf)

noncomputable def value (F : offer) (X : Tr) := yes (reader k F X)

theorem formula (F : offer) (X : Tr) :
    value k F X = 𝔼 r : Ks, yes (read k F (ShiftSecret.move r X)) := by
  rw [value]
  simp only [reader,OrderRank.chooseTest,Function.comp_apply,TriangleCenter.yes,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem reference (F : offer) :
    (expectation ($ᵗ Tr) fun X ↦ |value k F X - score fair F|) ≤ cost := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  have he (X : Tr) : |value k F X - score fair F| ≤
        𝔼 r : Ks, |yes (read k F (ShiftSecret.move r X)) - score fair F| := by
    rw [formula]
    refine le_trans ?_ (Finset.abs_expect_le _ _)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  refine le_trans (Finset.expect_le_expect fun X _ ↦ he X) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (fair_bound k F)
  exact Fintype.expect_equiv (ShiftSecret.change r) _ _ fun _ ↦ rfl

theorem arbitrary (F : offer) (s : Ks) (f : Ys) (hf : Bounded k f) :
    (𝔼 A : As, |value k F (draw s f A) - score zeroView F|) ≤ cost := by
  have ht : (𝔼 r : Ks, center k F (combine s r)) = score zeroView F := by
    rw [← average]
    exact Fintype.expect_equiv (Parity.flipBy s) _ _ fun _ ↦ rfl
  have hx (A : As) : |value k F (draw s f A) - score zeroView F| ≤
        𝔼 r : Ks, |yes (read k F (ShiftSecret.move r (draw s f A))) -
          center k F (combine s r)| := by
    rw [formula,← ht,← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine le_trans (Finset.expect_le_expect fun A _ ↦ hx A) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (zero_bound k F (combine s r) f hf)
  refine Fintype.expect_equiv (ShiftSecret.perm r) _ _ fun A ↦ ?_
  rw [ShiftSecret.draw_eq]
  rfl

theorem source (F : offer) :
    (expectation (IntervalTriangle.source k) fun X ↦ |value k F X - score zeroView F|) ≤ cost := by
  simp only [IntervalTriangle.source,Triangle.source,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  refine TriangleShuffle.upper _ _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (fun f h ↦ ?_)
  have hf := signal k s f fun i ↦ narrow_support_bound J _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i)
  refine le_trans (le_of_eq ?_) (arbitrary k F s _ hf)
  exact Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleZero
