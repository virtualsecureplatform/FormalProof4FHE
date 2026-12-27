import FormalProof4FHE.LWE.GSWOneCircularSelectedMaskPatterns
import FormalProof4FHE.LWE.GSWOneCircularNativeReserveRelease

/-! # Three views of the same genuine GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShortOrbit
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

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

/-! ## Off-diagonal products of two acceptance probabilities -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)
local notation "gate" => StoredParity.Circuit.wires k

local notation "emptyMask" => (fun _ : Fin (dimension k) ↦ false)

def read (D : offer) (x : Ks) := applyBit k x D false

def invert (D : offer) : offer := fun Y ↦ (! ·) <$> D Y

noncomputable def pair (V : Seen) (D : offer) (x y : Ks) :=
  𝔼 s, sign s x * sign s y * score (V s) (jointly (read k D x) (read k D y))

/-- Three evaluations of the same observer with independent private coins.
Only the first public mask changes between evaluations. -/
noncomputable def value (V : Seen) (D : offer) (x y : Ks) :=
  pair k V D emptyMask x + pair k V D emptyMask y - pair k V D x y

theorem read_size (P : Polynomial ℕ) (D : offer) (hd : Mixture gate D (P.eval k)) (x : Ks) :
    Mixture gate (read k D x) ((queryPoly P).eval k) := apply_budget k P x D hd false

theorem invert_size (P : Polynomial ℕ) (D : offer) (hd : Mixture gate D (P.eval k)) :
    Mixture gate (invert k D) ((P+1).eval k) := by
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact NativeReserve.invert hd

theorem decorrelate (Z : Label) (D : offer) (x y : Ks) (he : x ≠ y) :
    |𝔼 s, sign s x * sign s y * score (actual k Z s) D| ≤ gap k Z D := by
  let b := score uniformView D
  have hc : (𝔼 s, sign s x * sign s y * b) = 0 := by
    rw [← Finset.expect_mul,SelectedOrbit.flat,ite_eq_right he,zero_mul]
  rw [← sub_zero (𝔼 s, sign s x * sign s y * score (actual k Z s) D),← hc,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← mul_sub,abs_mul,law_eq]
  rcases Parity.unit s x with h|h <;> rcases Parity.unit s y with h'|h' <;>
    simp [h,h',NativeConditional.difference,b]

theorem bound (Z : Label) (D : offer) (x y : Ks)
    (hx : emptyMask ≠ x) (hy : emptyMask ≠ y) (he : x ≠ y) :
    |value k (actual k Z) D x y| ≤
      gap k Z (jointly (read k D emptyMask) (read k D x)) +
        gap k Z (jointly (read k D emptyMask) (read k D y)) +
        gap k Z (jointly (read k D x) (read k D y)) := by
  unfold value
  refine (abs_sub _ _).trans (add_le_add ?_ (decorrelate k Z _ x y he))
  exact (abs_add_le _ _).trans
    (add_le_add (decorrelate k Z _ _ x hx) (decorrelate k Z _ _ y hy))

end

/-! ## Extracting a linear contrast from a pair of masked views -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "topGap" => NativeHalf.gap k (NativePublic.first k)
local notation "Law" => NativeMeasure.law k
local notation "genuine" => actual k (NativeMeasure.self k)
local notation "tweak" => NativeHalf.flip k (NativePublic.first k)

local notation "emptyMask" => (fun _ : Fin (dimension k) ↦ false)

theorem complement_read (D : offer) (x : Ks) (Y : Store) :
    accept (read k (invert k D) x Y) = 1 - accept (read k D x Y) := by
  unfold read applyBit NativeShift.shifted invert Sketch.accept
  rw [probOutput_not_map,Bool.not_true,complement]
  rfl

theorem polarization (V : ProbComp (Store)) (D : offer) (x y : Ks) :
    score V (jointly (read k D x) (read k D y)) -
    score V (jointly (read k (invert k D) x) (read k (invert k D) y)) =
      score V (read k D x) + score V (read k D y) - 1 := by
  have h (Y : Store) :
      accept (jointly (read k D x) (read k D y) Y) -
        accept (jointly (read k (invert k D) x) (read k (invert k D) y) Y) =
      accept (read k D x Y) + accept (read k D y Y) - 1 := by
    rw [agree,agree,complement_read,complement_read]
    ring
  simp only [as_expectation,← expectation_sub,h]
  rw [expectation_sub,expectation_add,expectation_const]

noncomputable def delta (D : offer) (s : Ks) :=
  Law (self k) s D - Law (self k) s (tweak D)

theorem sign_empty (s : Ks) : sign s emptyMask = 1 := by
  simp [Parity.walsh,Parity.bitSign]

theorem sign_diff (D : offer) (s x : Ks) :
    sign s x * (score (genuine s) (read k D x) - score (genuine s) (read k (tweak D) x)) =
      delta k D s := by
  have he : read k (tweak D) x = applyBit k x D true :=
    (congrFun (SelectedMask.rotate_flip k (fun _ : Unit ↦ x) D) ()).symm
  rw [he,law_eq,law_eq]
  exact NativeOrbit.rotated_mean k D s x

noncomputable def change (D : offer) (x y : Ks) :=
  pair k genuine D x y - pair k genuine (invert k D) x y -
    (pair k genuine (tweak D) x y - pair k genuine (invert k (tweak D)) x y)

theorem linear (D : offer) (x y : Ks) :
    change k D x y = 𝔼 s, (sign s x + sign s y) * delta k D s := by
  unfold change pair
  simp only [← Finset.expect_sub_distrib,← mul_sub,polarization]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  conv_rhs =>
    rw [add_mul]
    lhs
    rw [← sign_diff k D s y]
  conv_rhs =>
    rhs
    rw [← sign_diff k D s x]
  ring

theorem combine (D : offer) (x y : Ks) :
    change k D emptyMask x + change k D emptyMask y - change k D x y =
      2 * 𝔼 s, delta k D s := by
  rw [linear,linear,linear,← Finset.expect_add_distrib,← Finset.expect_sub_distrib,Finset.mul_expect]
  exact Finset.expect_congr rfl fun s _ ↦ by rw [sign_empty]; ring

theorem identity (D : offer) (x y : Ks) :
    value k genuine D x y - value k genuine (invert k D) x y -
      (value k genuine (tweak D) x y - value k genuine (invert k (tweak D)) x y) =
      2 * 𝔼 s, delta k D s := by
  rw [← combine k D x y]
  unfold change value
  ring

theorem gap_eq (D : offer) : topGap D = |𝔼 s, delta k D s| := by
  rw [NativeOrbit.gap_eq]
  simp only [NativeOrbit.first_mean,delta]

theorem finite (D : offer) (x y : Ks) :
    2 * topGap D ≤ |value k genuine D x y| + |value k genuine (invert k D) x y| +
      (|value k genuine (tweak D) x y| + |value k genuine (invert k (tweak D)) x y|) := by
  rw [gap_eq,← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,← identity k D x y]
  exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))

end

end FormalProof4FHE.LWE.GSWOneCircular.ShortOrbit
