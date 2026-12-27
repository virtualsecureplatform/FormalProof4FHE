import FormalProof4FHE.LWE.GSWOneCircularSelectedOrbitMoment

/-! # Circular security from sparse changes in one public mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SelectedOrbit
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

/-! ## A response comparison supported on chosen mask changes -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "topGap" => NativeHalf.gap k (NativePublic.first k)
local notation "Law" => NativeMeasure.law k
local notation "genuine" => actual k (NativeMeasure.self k)
local notation "tweak" => NativeHalf.flip k (NativePublic.first k)

variable {J : Type} [Fintype J] (p : J → Bits (dimension k))

def rotate (D : offer) (b : Bool) := fun i ↦ rotations k D b (p i)

noncomputable def diff (D : offer) (s : Ks) (Y : Store) :=
  point k p (rotate k p D false) s Y - point k p (rotate k p D true) s Y

noncomputable def contrast (V : Seen) (D : offer) :=
  𝔼 s, expectation (V s) fun Y ↦ (diff k p D s Y)^2

theorem contrast_le (V : Seen) (D : offer) :
    contrast k p V D ≤
      2 * (second k p V (rotate k p D false) + second k p V (rotate k p D true)) := by
  simp only [contrast,second,← Finset.expect_add_distrib,Finset.mul_expect,
    ← expectation_add,← expectation_const_mul]
  refine Finset.expect_le_expect fun s _ ↦ Span.mono_E _ fun Y ↦ ?_
  unfold diff
  nlinarith [sq_nonneg (point k p (rotate k p D false) s Y + point k p (rotate k p D true) s Y)]

variable [Nonempty J]

theorem first_mean (D : offer) (s : Ks) :
    expectation (genuine s) (diff k p D s) =
      Law (self k) s D - Law (self k) s (tweak D) := by
  unfold diff
  simp only [point,expectation_sub,NativeSpread.finite_swap,expectation_const_mul,
    ← as_expectation,rotate,rotations,law_eq,← Finset.expect_sub_distrib,← mul_sub]
  exact (Finset.expect_congr rfl (fun i _ ↦ NativeOrbit.rotated_mean k D s (p i))).trans
    (Finset.expect_const Finset.univ_nonempty _)

theorem identical (D : offer) :
    topGap D = |𝔼 s, expectation (genuine s) (diff k p D s)| := by
  rw [NativeOrbit.gap_eq]
  simp only [NativeOrbit.first_mean,first_mean]

theorem square (D : offer) : (topGap D)^2 ≤ contrast k p genuine D := by
  rw [identical k p,sq_abs]
  refine (HelperEntropy.square_mean Finset.univ_nonempty
    (fun s ↦ expectation (genuine s) (diff k p D s))).trans ?_
  exact Finset.expect_le_expect fun _ _ ↦ NativeOrbit.mean_square _ _

end

/-! ## An equivalence with only the selected mask changes -/

section

open NativeOrbit (Views key)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable {J : ℕ → Type} [∀ i, Fintype (J i)] (p : ∀ i, J i → Bits (dimension i))

def Sparse := negligible (fun i ↦ ENNReal.ofReal (collision i (p i)))

def Hidden (Z : Marks) :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, J i → ViewObserver i),
    NativeMeasure.Budget P D →
      negligible (fun i ↦ ENNReal.ofReal (second i (p i) (actual i (Z i)) (D i)))

def Secure (V : Views) := ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (contrast i (p i) (V i) (D i)))

theorem secure_of_hidden {Z : Marks} (h : Hidden p Z) :
    Secure p (fun i ↦ actual i (Z i)) := by
  intro P D hd
  have hn (b : Bool) := h (queryPoly P) (fun i ↦ rotate i (p i) (D i) b)
    (fun i x ↦ apply_budget i P (p i x) _ (hd i) b)
  refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add (hn false) (hn true)))
  intro i
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (contrast_le i _ _ _)

variable [∀ i, Nonempty (J i)]

theorem sparse (h : ∀ i, Function.Injective (p i))
    (hs : negligible (fun i ↦ ENNReal.ofReal (1 / (Fintype.card (J i) : ℝ)))) :
    Sparse p := by
  unfold Sparse
  simp_rw [injected _ _ (h _)]
  exact hs

theorem hidden (hp : Sparse p) {Z : Marks} (h : NativeConditional.Secure Z) :
    Hidden p Z := by
  intro P D hd
  choose x y ht using fun i ↦ finite i (p i) (Z i) (D i)
  have hs := h (P+P+1) (fun i ↦ jointly (D i (x i)) (D i (y i))) (fun i ↦ by
    rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
    exact jointly_size (hd i _) (hd i _))
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (ht i)) (negligible_ofReal_add hs hp)

theorem zero_secure (hl : Hard dimension) (hp : Sparse p) :
    Secure p (fun i ↦ actual i 0) :=
  secure_of_hidden p (hidden p hp (NativeConditional.zero_secure hl))

theorem circular_of_secure (hl : Hard dimension) (h : Secure p key) : Circular := by
  apply (NativeHalf.circular_iff_first hl).mpr
  intro P D hd
  apply SearchFiber.decay_of_square _ (fun i ↦ abs_nonneg _)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (square i (p i) (D i))) (h P D hd)

theorem circular_iff (hl : Hard dimension) (hp : Sparse p) :
    Circular ↔ Secure p key :=
  ⟨fun h ↦ secure_of_hidden p (hidden p hp ((NativeConditional.circular_iff hl).mp h)),
    circular_of_secure p hl⟩

theorem circular_iff_hidden (hl : Hard dimension) (hp : Sparse p) :
    Circular ↔ Hidden p self :=
  ⟨fun h ↦ hidden p hp ((NativeConditional.circular_iff hl).mp h),
    fun h ↦ circular_of_secure p hl (secure_of_hidden p h)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SelectedOrbit
