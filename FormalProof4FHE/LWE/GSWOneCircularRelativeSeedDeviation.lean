import FormalProof4FHE.LWE.GSWOneCircularAggregateRepairSecurity

/-! # Bounding the error on valid tables relative to their probability -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeSeed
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

open FreeSet (aux)

open TriangleShuffle (reader)

open UniversalShuffle (maskError idealError chance)

open UniversalShuffle (mark value second diff integrate genuine_at ideal_at)
open NativeOrbit (jointly)
open TriangleWeak (gap)

/-! ## Squared seed deviations on the successful part of the experiment -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k

theorem estimate {x y z c e : ℝ} (hc : 0 ≤ c)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (h : |x-y| ≤ c+e) :
    |y-z|^2 ≤ 2*c + 4*(e^2+(x-z)^2) := by
  have h₁ : |y-z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
  have h₂ : |y-z| ≤ c+e+|x-z| := by
    refine (abs_sub_le y x z).trans (add_le_add_left ?_ _)
    rwa [abs_sub_comm]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (y-z))
  have h₄ := mul_le_mul_of_nonneg_left h₁ hc
  nlinarith only [h₃,h₄,sq_nonneg (|y-z|-2*e),sq_nonneg (|y-z|-2*|x-z|),sq_abs (x-z)]

noncomputable def charged (X : Tr) := mark k X * (maskError k X.1)^2

theorem point (he : B ≤ v) (F : offer) (X : Tr) :
    ((gap k F)^2 - 2*cost) * mark k X ≤ 4 * (charged k X + value k F X) := by
  unfold charged mark
  split
  next h =>
    obtain ⟨s,f,hf,heq⟩ := h
    have ht := genuine_at k he X.1 s f hf F
    rw [heq] at ht
    rw [mul_one,one_mul,sub_le_iff_le_add',TriangleWeak.gap]
    exact estimate (UniversalShuffle.cost_pos k) (VoteCurve.unit _) (VoteCurve.unit _) ht
  simp only [mul_zero,zero_mul,zero_add,value]
  positivity

noncomputable def paid (P : ProbComp Tr) := expectation P (charged k)

noncomputable def uniformCost (Q : ProbComp Tr) :=
  expectation Q fun X ↦ (idealError k X)^2

theorem genuine (he : B ≤ v) (P : ProbComp Tr) (F : offer) :
    ((gap k F)^2 - 2*cost) * chance k P ≤ 4 * (paid k P + second k P F) := by
  have h := integrate P (point k he F)
  rw [expectation_const_mul,expectation_const_mul,expectation_add] at h
  exact h

theorem uniform (Q : ProbComp Tr) (F : offer) : second k Q F ≤ uniformCost k Q := by
  refine integrate Q fun X ↦ ?_
  have h := ideal_at k X F
  rw [value,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end

/-! ## A relative bound with no loss on compiler precision -/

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

noncomputable def charge (P Q : ProbComp Tr) (F : offer) :=
  let G := reader k F
  paid k P + ((diff k P Q (jointly G G) + 2*diff k P Q G) + uniformCost k Q)

theorem comparison (P Q : ProbComp Tr) (F : offer) :
    paid k P + second k P F ≤ charge k P Q F := by
  have hc : score fair F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have hh := mul_le_mul_of_nonneg_right hc.2 (abs_nonneg
    (score P (reader k F) - score Q (reader k F)))
  have hl := mul_le_mul_of_nonneg_left
    (neg_le_abs (score P (reader k F) - score Q (reader k F))) hc.1
  have he := uniform k Q F
  rw [UniversalShuffle.expand] at he
  rw [UniversalShuffle.expand,charge]
  simp only [UniversalShuffle.diff]
  linarith only [he,hh,hl,le_abs_self (score P (jointly (reader k F) (reader k F)) -
    score Q (jointly (reader k F) (reader k F)))]

theorem finite (he : B ≤ v) (P Q : ProbComp Tr) (F : offer) :
    ((gap k F)^2 - 2*cost) * chance k P ≤ 4 * charge k P Q F :=
  (genuine k he P F).trans (mul_le_mul_of_nonneg_left (comparison k P Q F) (by norm_num))

theorem relative (he : B ≤ v) (P Q : ProbComp Tr) (F : offer)
    {z : ℝ} (hz : 0 ≤ z) (hs : 1 ≤ z * chance k P) :
    (gap k F)^2 ≤ 2*cost + 4*(z*charge k P Q F) := by
  have hh : 0 ≤ paid k P := by
    unfold paid expectation
    exact Finset.sum_nonneg fun X _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (show 0 ≤ charged k X by unfold charged mark; split <;> simp [sq_nonneg])
  have hu : 0 ≤ uniformCost k Q := by
    unfold uniformCost expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hc : 0 ≤ charge k P Q F := by
    unfold charge UniversalShuffle.diff
    dsimp
    positivity
  rw [← sub_le_iff_le_add']
  rcases le_total ((gap k F)^2 - 2*cost) 0 with h|h
  · exact h.trans (by positivity)
  refine (le_mul_of_one_le_right h hs).trans ?_
  rw [mul_left_comm,← mul_left_comm z 4]
  exact mul_le_mul_of_nonneg_left (finite k he P Q F) hz

end

/-! ## Only the distinguishing and seed terms need a relative rate -/

section

open UniversalShuffle (Laws)
open IntervalOrdinary (Readers Efficient)
open PackedRange (twice)

variable (P Q : Laws) (z : ℕ → ℝ)

def SmallAt (e : ℕ → ℝ) := negligible (fun i ↦ ENNReal.ofReal (z i * e i))
def Success := ∀ᶠ i in atTop, 0 ≤ z i ∧ 1 ≤ z i * chance i (P i)
def Accurate := SmallAt z (fun i ↦ paid i (P i)) ∧ SmallAt z (fun i ↦ uniformCost i (Q i))
def Close := ∀ (C : Polynomial ℕ) (G : Readers), Efficient C G →
  SmallAt z (fun i ↦ UniversalShuffle.diff i (P i) (Q i) (G i))

theorem rate (ha : Accurate P Q z) (hc : Close P Q z)
    (C : Polynomial ℕ) (F : Observers) (hf : Small F C) :
    SmallAt z (fun i ↦ charge i (P i) (Q i) (F i)) := by
  have h₁ := hc (TriangleShuffle.budget C) (fun i ↦ reader i (F i))
    (fun i ↦ TriangleShuffle.efficient i C _ (hf i))
  have h₂ := hc (UniversalShuffle.budget C)
    (fun i ↦ jointly (reader i (F i)) (reader i (F i)))
    (fun i ↦ UniversalShuffle.efficient i C _ (hf i))
  have hh := negligible_ofReal_add ha.1
    (negligible_ofReal_add (negligible_ofReal_add h₂ (PackedRange.twice h₁)) ha.2)
  simp only [SmallAt,charge,mul_add,mul_left_comm (z _) (2:ℝ)]
  exact hh

theorem reduce (hs : Success P z) (F : Observers)
    (hr : SmallAt z (fun i ↦ charge i (P i) (Q i) (F i))) : TriangleWeak.Near F := by
  have hh := negligible_ofReal_add (PackedRange.twice IntervalTriangle.small_cost)
    (PackedRange.twice (PackedRange.twice hr))
  refine TableMoment.root (f := fun i ↦ gap i (F i)) (fun _ ↦ abs_nonneg _) ?_ hh
  filter_upwards [hs,IntervalTriangle.enough] with i hi he
  exact (relative i he (P i) (Q i) (F i) hi.1 hi.2).trans (le_of_eq (by ring))

theorem family (hl : OuterLWE.Secure FreeSet.index aux)
    (hs : Success P z) (ha : Accurate P Q z) (hc : Close P Q z) :
    Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,fun C F hf ↦ ?_⟩
  exact (TriangleWeak.compiled hl C F hf).mpr ((TriangleWeak.amplified F).mp
    (reduce P Q z hs F (rate P Q z ha hc C F hf)))

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeSeed
