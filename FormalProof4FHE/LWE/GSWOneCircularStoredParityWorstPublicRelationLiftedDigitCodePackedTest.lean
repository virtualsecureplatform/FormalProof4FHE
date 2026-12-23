import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedGap

/-! # Transferring Boolean tests from compressed views to uniform views -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open FormalProof4FHE.BlockBinary

def testResponse (d : View k → Bool) : Response k :=
  fun s v i ↦ if d v then s i else !(s i)

theorem test_correct (d : View k → Bool) (s : Secret k) (v : View k) :
    testResponse k d s v = s ↔ d v = true := by
  unfold testResponse
  cases d v
  · simp only [Bool.false_eq_true,ite_false,iff_false]
    intro he
    have hi := congrFun he 0
    cases hs : s 0 <;> simp [hs] at hi
  · simp

theorem test_transfer (hl : Hard size) (B : Polynomial ℕ) (d : ∀ j, View j → Bool)
    (hd : ∀ j, Builds (Circuit.wires j) {d j} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |linearRate j (testResponse j (d j)) - baseAccept j (d j)|) := by
  have hg (j : ℕ) (s : Secret j) : Fits j (testResponse j (d j) s) ((B+1).eval j) := by
    intro i
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hd j) (.constant _ false) (fun z _ ↦ if z then s i else !(s i))
  have ht := linear_transfer hl (B+1) (fun j ↦ testResponse j (d j)) hg
  simp only [packed_mean,test_correct] at ht
  exact ht

def observeTest (d : View k → Bool) (v : View k) : ProbComp Bool := pure (d v)

theorem test_law (d : View k → Bool) :
    |linearRate k (testResponse k d) - uniformAccept k d| =
      LearningWithErrors.realAdvantage (binary N M (fresh k))
        (liftObserver (native k) N pub (observeTest k d)) := by
  rw [← zero_advantage]
  unfold ProbComp.boolDistAdvantage
  simp only [zero,ideal,map_eq_bind_pure_comp,Function.comp_def,LearningWithErrors.distr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind,observeTest,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    eq_comm (a := true),linearRate,test_correct,uniformAccept]
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]


theorem test_uniform (hl : Hard size) (B : Polynomial ℕ) (d : ∀ j, View j → Bool)
    (hd : ∀ j, Builds (Circuit.wires j) {d j} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |linearRate j (testResponse j (d j)) - uniformAccept j (d j)|) := by
  have hh := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  let O := fun j ↦ observeTest j (d j)
  have ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O B := by
    intro j
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ d j,
      fun _ ↦ zero_le_one,by simp,fun _ ↦ hd j,?_⟩
    intro x
    simp [O,observeTest]
  simp_rw [test_law]
  exact Restriction.wide_negligible (r := dimension)
    (fun j ↦ liftObserver (native j) (dimension j) (publicSamples j) (O j))
    (zero_native _ hh ho)

theorem base_uniform (hl : Hard size) (B : Polynomial ℕ) (d : ∀ j, View j → Bool)
    (hd : ∀ j, Builds (Circuit.wires j) {d j} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |baseAccept j (d j) - uniformAccept j (d j)|) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (test_transfer hl B d hd)
    (test_uniform hl B d hd))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (linearRate _ _) (baseAccept _ _)]
  exact abs_sub_le _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
