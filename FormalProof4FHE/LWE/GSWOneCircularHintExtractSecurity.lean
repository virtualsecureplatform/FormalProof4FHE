import FormalProof4FHE.LWE.GSWOneCircularHintExtractDistribution

/-! # Unconditional bounds for the masked linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintExtract
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (low)
open TriangleCenter (yes)
open RecycleVariance (error)
open NativeBias (uniform_average)
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open SquarePad (atHint gap linked separate)

/-! ## Exchanging the random error and the uniform input -/

section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem commute (P : ProbComp Y) (f : X → Y → ℝ) :
    (𝔼 x, expectation P (f x)) = expectation P (fun y ↦ 𝔼 x, f x y) := by
  simp only [expectation,Fintype.expect_eq_sum_div_card,← mul_div_assoc,
    Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem average (P : ProbComp Y) (f : Y → ℝ) (b r : ℝ) (h : ∀ y, |f y-b| ≤ r) :
    |expectation P f - b| ≤ r := by
  have hs : expectation P f - b = ∑ y, (probOutput P y).toReal * (f y - b) := by
    conv_lhs => rw [← expectation_const P b]
    simp only [expectation,mul_sub,Finset.sum_sub_distrib]
  rw [hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← expectation_const P r]
  exact Finset.sum_le_sum fun y _ ↦ by
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (h y) ENNReal.toReal_nonneg

end

/-! ## Averaging over the full noise sampler -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

theorem words_average {q : ℕ} [NeZero q] (f : ZMod (q^2) → ℝ) :
    (𝔼 u, f u) = 𝔼 l, 𝔼 v, f (HighWord.join l v) := by
  rw [← Fintype.expect_equiv words (fun u ↦ f (HighWord.join u.1 u.2)) f (fun _ ↦ rfl),
    NativePad.avg_prod]

theorem given (h : G) (F : Observe) :
    score (OneSquare.sample k) (atHint k F h) =
    𝔼 s, score (SquarePad.row k s (h + OneSquare.linear k s)) (fun X ↦ F (h,X)) := by
  simp only [OneSquare.sample,HighWord.evaluate,SquarePad.fixed]

theorem joined (F : Observe) :
    score (linked k) F =
      𝔼 l, expectation (RadixDrift.coins Q L S R)
        (fun e ↦ value k l (HighWord.bump L S p e) F) := by
  rw [SquarePad.linked_score,words_average]
  refine Finset.expect_congr rfl fun l _ ↦ ?_
  simp only [given,SquarePad.row_score,HighWord.raw,yes,PartialSearch.event,commute]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  simp only [value,NativePad.avg_prod]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_congr rfl fun u _ ↦ ?_
  rw [Finset.expect_comm]
  simp only [combineRow,offset,RadixDrift.sum,yes,add_assoc]

theorem fresh (F : Observe) : score (separate k) F = 𝔼 l, target k l F := by
  rw [SquarePad.separate_score,words_average]
  refine Finset.expect_congr rfl fun l _ ↦ Finset.expect_congr rfl fun u _ ↦ ?_
  rw [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact (Fintype.expect_equiv (SquarePad.translation k (HighWord.join l u))
    _ (fun X ↦ yes (F (HighWord.join l u,X))) (fun _ ↦ rfl)).trans (NativePad.avg_prod _)

end

/-! ## Unconditional privacy with an arbitrary short label and the full lower hint -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

variable {J : Type} [Fintype J]

theorem finite (F : Observe) (g : G → J) (hf : Uses k F g) :
    gap k F ≤ Real.sqrt (Fintype.card J / (2:ℝ)^d) / 2 := by
  rw [gap,joined,fresh]
  exact uniform_average _ _ fun l ↦ average _ _ _ _ fun e ↦ priced k l _ F g hf

theorem low (F : Observe) (K : ZMod Q → OneSquare.Input k → ProbComp Bool)
    (hf : ∀ h X, F (h,X) = K (HighWord.lo h) X) : gap k F = 0 := by
  have he (l z : ZMod Q) : value k l z F = target k l F := by
    simp only [value,target,hf,HighWord.lo_join]
    rw [NativePad.avg_prod]
    simp only [exact_low,Fintype.expect_const]
  rw [gap,joined,fresh]
  simp only [he,expectation_const,sub_self,abs_zero]

theorem price {m j N : ℕ} (hc : N * 2^(2*j) ≤ 2^m) :
    Real.sqrt (N / (2:ℝ)^m) / 2 ≤ (1/2:ℝ)^j := by
  have h : Real.sqrt (N / (2:ℝ)^m) ≤ (1/2:ℝ)^j := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,mul_comm j,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact_mod_cast hc
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h

theorem bounded (F : Observe) (hc : Fintype.card J * 2^(2*w) ≤ 2^d)
    (g : G → J) (hf : Uses k F g) : gap k F ≤ (1/2:ℝ)^w :=
  (finite k F g hf).trans (price hc)

end

section
def Bounded (k : ℕ) (F : SquarePad.Input k → ProbComp Bool) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J * 2^(2*width (FreeSet.index k)) ≤ 2^(aux k) ∧
    ∃ g, Uses (J := J) k F g

theorem secure (F : SquarePad.Readers) (h : ∀ᶠ i in atTop, Bounded i (F i)) :
    SquarePad.Near F := by
  refine negligible_of_eventuallyLE ?_ FreeSet.decay
  filter_upwards [h] with i hi
  obtain ⟨J,_,hc,g,hg⟩ := hi
  exact ENNReal.ofReal_le_ofReal (bounded i (F i) hc g hg)

theorem compiled (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Bounded i (SquarePad.read i (F i))) :
    DigitSlice.Secure noise F :=
  (SquarePad.compiled hl P F hf).mpr (secure _ h)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintExtract
