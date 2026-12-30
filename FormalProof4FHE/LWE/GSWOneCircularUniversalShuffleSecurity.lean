import FormalProof4FHE.LWE.GSWOneCircularUniversalShuffleFixed

/-! # An inverse polynomial fraction of valid tables suffices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniversalShuffle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open FreeSet (aux)

open TriangleShuffle (reader)

/-! ## Two evaluations suffice for a lower bound on the valid mass -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k

open NativeOrbit (jointly)
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "W" => IntervalTriangle.signals k

noncomputable def diff (P Q : ProbComp Tr) (G : Test) :=
  |score P G - score Q G|

theorem expand (P : ProbComp Tr) (F : offer) :
    let G := reader k F
    let p := score fair F
    second k P F = score P (jointly G G) - 2*p*score P G + p^2 := by
  have he (X : Tr) : value k F X = yes (jointly (reader k F) (reader k F) X)
      - 2*score fair F*yes (reader k F X) + score fair F^2 := by
    have hi : yes (jointly (reader k F) (reader k F) X) =
        yes (reader k F X) * yes (reader k F X) := NativeOrbit.agree _ _ _
    rw [value,hi]
    ring
  rw [second,funext he]
  simp only [SquaredBias.expectation_sub,expectation_add,expectation_const,
    expectation_const_mul,score,PartialSearch.event]
  rfl

theorem second_le (P Q : ProbComp Tr) (F : offer) :
    let G := reader k F
    second k P F ≤ (diff k P Q (jointly G G) + 2 * diff k P Q G) + reference k Q := by
  have hc : score fair F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  refine le_trans ?_ (add_le_add le_rfl (baseline k Q F))
  rw [expand,expand]
  have hh := mul_le_mul_of_nonneg_right hc.2 (abs_nonneg
    (score P (reader k F) - score Q (reader k F)))
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (score P (reader k F) - score Q (reader k F))) hc.1
  unfold diff
  linarith only [hh,hl,le_abs_self (score P (jointly (reader k F) (reader k F)) -
    score Q (jointly (reader k F) (reader k F)))]

theorem finite (he : B ≤ v) (P Q : ProbComp Tr) (F : offer) :
    let G := reader k F
    (TriangleWeak.gap k F)^2 * chance k P ≤
      ((diff k P Q (jointly G G) + 2 * diff k P Q G) + reference k Q) +
      2 * (cost + price k P) :=
  (actual k he P F).trans (add_le_add (second_le k P Q F) le_rfl)

noncomputable def budget (P : Polynomial ℕ) := TriangleShuffle.budget P + TriangleShuffle.budget P + 1

theorem efficient (P : Polynomial ℕ) (F : offer) (hf : Mixture (StoredParity.Circuit.wires k) F (P.eval k)) :
    Mixture W (jointly (reader k F) (reader k F)) ((budget P).eval k) := by
  rw [budget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  have h := TriangleShuffle.efficient k P F hf
  exact NativeOrbit.jointly_size h h

end

/-! ## A sufficient comparison with only polynomially frequent valid tables -/

section

open NativeOrbit (jointly)
open IntervalOrdinary (Readers Efficient)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Laws := ∀ i, ProbComp (IntervalTriangle.Table i)

variable (P Q : Laws)

def Frequent := ∃ C : Polynomial ℕ, ∀ᶠ i in atTop,
  1 ≤ ((C.eval i : ℕ) : ℝ) * chance i (P i)

def Close := ∀ (C : Polynomial ℕ) (G : Readers), Efficient C G →
  negligible (fun i ↦ ENNReal.ofReal (diff i (P i) (Q i) (G i)))

def SmallMasks := negligible (fun i ↦ ENNReal.ofReal (price i (P i)))
def SmallJoint := negligible (fun i ↦ ENNReal.ofReal (reference i (Q i)))

def Pair := Frequent P ∧ SmallMasks P ∧ SmallJoint Q

def Tested (F : Observers) :=
  let G := fun i ↦ reader i (F i)
  (negligible (fun i ↦ ENNReal.ofReal (diff i (P i) (Q i) (G i)))) ∧
  negligible (fun i ↦ ENNReal.ofReal (diff i (P i) (Q i) (jointly (G i) (G i))))

theorem tested (h : Close P Q) (C : Polynomial ℕ) (F : Observers) (hf : Small F C) :
    Tested P Q F :=
  ⟨h (TriangleShuffle.budget C) _ (fun i ↦ TriangleShuffle.efficient i C _ (hf i)),
    h (budget C) _ (fun i ↦ efficient i C _ (hf i))⟩

theorem reduce (h : Pair P Q) (F : Observers) (ht : Tested P Q F) : TriangleWeak.Near F := by
  obtain ⟨⟨C,hc⟩,hp,hq⟩ := h
  obtain ⟨h₁,h₂⟩ := ht
  have he := scaled C (negligible_ofReal_add
    (negligible_ofReal_add (negligible_ofReal_add h₂ (PackedRange.twice h₁)) hq)
    (PackedRange.twice (negligible_ofReal_add IntervalTriangle.small_cost hp)))
  refine TableMoment.root (f := fun i ↦ TriangleWeak.gap i (F i)) (fun _ ↦ abs_nonneg _) ?_ he
  filter_upwards [hc,IntervalTriangle.enough] with i hi hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite i hb (P i) (Q i) (F i))
    (Nat.cast_nonneg _))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (sq_nonneg _) hi

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Pair P Q) (hc : Close P Q) :
    Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,fun C F hf ↦ ?_⟩
  exact (TriangleWeak.compiled hl C F hf).mpr
    ((TriangleWeak.amplified F).mp (reduce P Q h F (tested P Q hc C F hf)))

end

end FormalProof4FHE.LWE.GSWOneCircular.UniversalShuffle
