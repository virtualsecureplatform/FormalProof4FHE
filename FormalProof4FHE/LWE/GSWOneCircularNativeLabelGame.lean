import FormalProof4FHE.LWE.GSWOneCircularNativeLabelAverage

/-! # A one-bit comparison on the original stored-key observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLabel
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

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
open NativeOrbit (actual contrast key reference responseDiff Secure Views Near)
open HelperEntropy (modulus_split)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "rootIndex" => atRoot k
open NativeOffset (Apart perturbed independent Positions genuine sample loose finish independentKey)
open NativeOrbit (Close as_expectation)

open NativeOffset (altered flipped Offsets independent_close)

/-- A wrong projection may depend on the given encryption secret,
the entire matrix product and the true label. -/
theorem close (hl : Hard dimension) (L : Offsets)
    (h : ∀ᶠ i in atTop, ∀ s, Good (L i s)) : Close (altered L) reference := by
  intro P
  obtain ⟨ε,he,hu⟩ := independent_close hl P
  refine ⟨_,negligible_ofReal_add error_small he,?_⟩
  filter_upwards [smaller,hu,h] with i hk hi ha
  intro s d hd
  have hh := hi s d hd
  rw [independentKey,dite_eq_left hk] at hh
  rw [altered,dite_eq_left hk]
  exact (abs_sub_le _ _ _).trans (add_le_add (statistical i hk d s _ (ha s)) hh)

theorem flipped_close (hl : Hard dimension) (a : Positions) : Close (flipped a) reference :=
  close hl _ (Eventually.of_forall fun i s ↦ good_bit i a s)

theorem sample_exact (hk : rootIndex ≤ k) (d : offer) (s : Ks) :
    score (NativeAux.compressedView k hk s (NativeMeasure.self k s)) d =
      score (sample k hk 0 s) d := by
  simp only [as_expectation,NativeAux.compressedView,expectation_map,NativeAux.draw,
    sample,NativeOffset.finish,SquaredBias.expectation_bind_nested,expectation_pure,Pi.zero_apply,
    add_zero,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.compressed,NativeMeasure.self]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  conv_rhs =>
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]

noncomputable def mean (V : Seen) (d : offer) := 𝔼 s, score (V s) d

noncomputable def liftedGap (d : offer) := |score realView d - mean k (altered 0 k) d|

noncomputable def idealGap (a : Positions) (d : offer) :=
  |mean k (flipped a k) d - score uniformView d|

noncomputable def difference (a : Positions) (d : offer) :=
  |mean k (altered 0 k) d - mean k (flipped a k) d|

theorem lifted_small (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (liftedGap i (d i))) := by
  obtain ⟨ε,he,ht⟩ := NativeAux.transfer hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [smaller,ht] with i hk hi
  apply ENNReal.ofReal_le_ofReal
  rw [liftedGap,mean,← NativeMeasure.real_law,altered,dite_eq_left hk,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have hx := hi hk (NativeMeasure.self i) (fun _ ↦ d i) (fun _ ↦ hd i)
  simp_rw [← NativeOrbit.law_eq]
  simp only [sample_exact] at hx
  exact hx

theorem ideal_small (hl : Hard dimension) (a : Positions) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (idealGap i a (d i))) := by
  obtain ⟨ε,he,ht⟩ := flipped_close hl a P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [idealGap,mean]
  conv_lhs =>
    arg 1
    rhs
    rw [← Finset.expect_const (ι := Bits (dimension i)) Finset.univ_nonempty
      (score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (d i))]
  exact uniform_average _ _ fun s ↦ hi s _ (hd i)

def Stable (a : Positions) := ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i),
  Small d P → negligible (fun i ↦ ENNReal.ofReal (difference i a (d i)))

theorem close_ideal (a : Positions) (d : offer) :
    abs (|score realView d - score uniformView d| - difference k a d) ≤
      liftedGap k d + idealGap k a d := by
  unfold difference
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [idealGap,abs_sub_comm]

/-- The two auxiliary games differ by one low bit of the hidden
projection. The test is the original stored-key observer in both. -/
theorem circular_iff (hl : Hard dimension) (a : Positions) : Circular ↔ Stable a := by
  constructor
  · intro h P d hd
    refine negligible_of_le ?_ (negligible_ofReal_add (NativeFlip.real_to_ideal hl h P d hd)
      (negligible_ofReal_add (lifted_small hl P d hd) (ideal_small hl a P d hd)))
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp (close_ideal i a (d i))).1]
  intro h P d hd
  have hu := negligible_ofReal_add (h P d hd)
    (negligible_ofReal_add (lifted_small hl P d hd) (ideal_small hl a P d hd))
  refine negligible_of_le ?_ (negligible_ofReal_add hu (NativeFlip.zero_to_ideal hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (zero _ _ _ _) _)]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp (close_ideal i a (d i))).2

end FormalProof4FHE.LWE.GSWOneCircular.NativeLabel
