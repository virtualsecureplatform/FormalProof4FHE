import FormalProof4FHE.LWE.GSWOneCircularNativeOrbitParity

/-! # Circular security and the squared response on genuine keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## The squared contrast of the two possible public responses -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Store" => StoredParity.Circuit.View k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "topGap" => NativeHalf.gap k (NativePublic.first k)
local notation "Law" => NativeMeasure.law k
local notation "Rate" => Bits (dimension k) → ViewObserver k
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open SquaredBias (expectation_sub)
open NativeMeasure (apply_law apply_budget)
local notation "genuine" => actual k (NativeMeasure.self k)
local notation "tweak" => NativeHalf.flip k (NativePublic.first k)

def rotations (d : offer) (b : Bool) : Rate := fun x ↦ applyBit k x d b

noncomputable def responseDiff (d : offer) (s : Ks) (Y : Store) :=
  point k (rotations k d false) s Y - point k (rotations k d true) s Y

noncomputable def contrast (V : Seen) (d : offer) :=
  𝔼 s, expectation (V s) fun Y ↦ (responseDiff k d s Y)^2

theorem contrast_le (V : Seen) (d : offer) :
    contrast k V d ≤ 2 * (second k V (rotations k d false) + second k V (rotations k d true)) := by
  simp only [contrast,second,← Finset.expect_add_distrib,Finset.mul_expect,
    ← expectation_add,← expectation_const_mul]
  refine Finset.expect_le_expect fun s _ ↦ Span.mono_E _ fun Y ↦ ?_
  unfold responseDiff
  nlinarith [sq_nonneg (point k (rotations k d false) s Y + point k (rotations k d true) s Y)]

theorem rotated_mean (d : offer) (s x : Ks) :
    sign s x * (Law (self k) s (applyBit k x d false) - Law (self k) s (applyBit k x d true)) =
      Law (self k) s d - Law (self k) s (tweak d) := by
  rw [apply_law,apply_law,NativeDiagonal.signs]
  cases parity x s <;> simp

theorem first_mean (d : offer) (s : Ks) :
    expectation (genuine s) (responseDiff k d s) =
      Law (self k) s d - Law (self k) s (tweak d) := by
  unfold responseDiff
  simp only [point,NativeDiagonal.probe,expectation_sub,HelperEntropy.exchange,
    expectation_const_mul,← as_expectation,rotations,law_eq,← Finset.expect_sub_distrib,← mul_sub]
  exact (Finset.expect_congr rfl (fun x _ ↦ rotated_mean k d s x)).trans
    (Finset.expect_const Finset.univ_nonempty _)

theorem gap_eq (d : offer) :
    topGap d = |𝔼 s, expectation (genuine s) (responseDiff k d s)| := by
  simp only [first_mean,Finset.expect_sub_distrib]
  simp only [NativeMeasure.self,NativeMeasure.real_law,
    NativeHalf.gap]

theorem mean_square {A : Type} [Fintype A] (μ : ProbComp A) (f : A → ℝ) :
    (expectation μ f)^2 ≤ expectation μ (fun x ↦ (f x)^2) :=
  NativeDiagonal.weighted_square (fun _ ↦ ENNReal.toReal_nonneg) (total μ) f

theorem gap_sq (d : offer) : (topGap d)^2 ≤ contrast k genuine d := by
  rw [gap_eq,sq_abs]
  refine (HelperEntropy.square_mean Finset.univ_nonempty
    (fun s ↦ expectation (genuine s) (responseDiff k d s))).trans ?_
  exact Finset.expect_le_expect fun s _ ↦ mean_square _ _

end

/-! ## Equivalence with small expected squared contrast -/

section

variable (k : ℕ)

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open SquaredBias (expectation_sub)
open NativeMeasure (apply_law apply_budget)

abbrev Views := ∀ i, Bits (dimension i) → ProbComp (StoredParity.Circuit.View i)

def Secure (V : Views) := ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
  negligible (fun i ↦ ENNReal.ofReal (contrast i (V i) (d i)))

def key : Views := fun i ↦ actual i (self i)

theorem secure_of_hidden {Z : Marks} (h : Hidden Z) :
    Secure (fun i ↦ actual i (Z i)) := by
  intro P d hd
  have hn (b : Bool) := h (queryPoly P) (fun i ↦ rotations i (d i) b)
    (fun i x ↦ apply_budget i P x _ (hd i) b)
  refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add (hn false) (hn true)))
  intro i
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (contrast_le i _ _)

theorem circular_of_secure (hl : Hard dimension) (h : Secure key) : Circular := by
  apply (NativeHalf.circular_iff_first hl).mpr
  intro P d hd
  apply SearchFiber.decay_of_square _ (fun i ↦ abs_nonneg _)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (gap_sq i (d i))) (h P d hd)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure key :=
  ⟨fun h ↦ secure_of_hidden (hidden (NativeMeasure.self_hides hl h)),circular_of_secure hl⟩

theorem circular_iff_hidden (hl : Hard dimension) : Circular ↔ Hidden self :=
  ⟨fun h ↦ hidden (NativeMeasure.self_hides hl h),
    fun h ↦ circular_of_secure hl (secure_of_hidden h)⟩

theorem zero_secure (hl : Hard dimension) :
    Secure (fun i ↦ actual i 0) := secure_of_hidden (zero_hidden hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
