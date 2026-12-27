import FormalProof4FHE.LWE.GSWOneCircularErasedRowsAverage

/-! # The exact scaling of the gap when the selected rows are omitted -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ErasedRows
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

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

/-! ## Exact scaling by the number of erased coordinates -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)

variable (U : Finset (Fin (dimension k)))

open NativeHints (record restore)

theorem injective : Function.Injective (restore k U) := by
  intro x y h
  funext i
  simpa [restore,Finset.mem_compl.mp i.property] using congrFun h i.val

theorem image :
    Finset.univ.filter (Off k U) = Finset.univ.image (restore k U) := by
  ext s
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro h
    refine ⟨record k U s,funext fun i ↦ ?_⟩
    by_cases hi : i ∈ U
    · exact (NativeHints.inside k U s hi).trans (h i hi).symm
    exact NativeHints.outside k U s hi
  rintro ⟨l,rfl⟩ i hi
  simp [restore,hi]

theorem condition (f : (Ks) → ℝ) :
    (2:ℝ)^U.card * (𝔼 s, if Off k U s then f s else 0) =
      𝔼 a, f (restore k U a) := by
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,image,Finset.sum_image (injective k U).injOn,
    Fintype.expect_eq_sum_div_card]
  have hu : U.card ≤ N := by simpa using U.card_le_univ
  have hb : Fintype.card (Bits N) = 2^U.card * Fintype.card (NativeHints.Label k U) := by
    simp only [Bits,NativeHints.Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_coe,Finset.card_compl,← pow_add,Nat.add_sub_of_le hu]
  rw [hb,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc]
  exact mul_div_mul_left _ _ (by positivity)

theorem exact_gap (Z : Label) (D : offer) :
    (2:ℝ)^U.card * centered k Z (scrub k U D) =
      𝔼 a, difference k Z (restore k U a) D := by
  refine Eq.trans ?_ (condition k U (fun s ↦ difference k Z s D))
  unfold NativeMeasure.centered
  rw [uniform]
  conv_lhs =>
    rhs
    rhs
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Ks))) Finset.univ_nonempty
      (score uniformView D)]
  rw [← Finset.expect_sub_distrib]
  refine congrArg ((2:ℝ)^U.card * ·) (Finset.expect_congr rfl ?_)
  intro s _
  rw [law]
  split <;> simp [NativeConditional.difference]

theorem link (D : offer) :
    |(2:ℝ)^U.card * centered k (self k) (scrub k U (randomize k D)) -
      centered k (self k) D| ≤ loss k := by
  rw [exact_gap]
  rw [← Finset.expect_const (s := Finset.univ (α := NativeHints.Label k U))
    Finset.univ_nonempty (centered k (self k) D),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun a _ ↦ ?_)
  rw [NativeConditional.difference,SparseFlip.fair_rotation,NativeMeasure.centered,
    sub_sub_sub_cancel_right]
  exact SingleOrbit.stable k D _

end

/-! ## Circular security is equivalent to security with logarithmically many rows omitted -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)

local notation "realView" => GSWOneCircular.real (native k) N (publicSamples k) (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N (publicSamples k) (fresh k)

variable (U : Finset (Fin (dimension k)))

noncomputable def realGap (D : offer) := |score realView D - score uniformView D|

noncomputable def zeroGap (D : offer) := |score zeroView D - score uniformView D|

noncomputable def adv (D : offer) :=
  advantage (native k) N (publicSamples k) (fresh k) D

theorem smaller (D : offer) : adv k D ≤ realGap k D + zeroGap k D := by
  unfold adv GSWOneCircular.advantage realGap zeroGap
  rw [abs_sub_comm (score zeroView D)]
  exact abs_sub_le _ _ _

theorem larger (D : offer) : realGap k D ≤ adv k D + zeroGap k D :=
  abs_sub_le (score realView D) (score zeroView D) (score uniformView D)

theorem relation (D : offer) : realGap k D = |centered k (self k) D| := by
  rw [NativeMeasure.centered,NativeMeasure.self,NativeMeasure.real_law]
  rfl

theorem finite (D : offer) :
    realGap k D ≤ (2:ℝ)^U.card *
      (adv k (scrub k U (randomize k D)) + zeroGap k (scrub k U (randomize k D))) + loss k := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (larger k _) (by positivity)) le_rfl)
  rw [relation,relation,← abs_of_nonneg (show 0 ≤ (2:ℝ)^U.card by positivity),← abs_mul]
  let a := (2:ℝ)^U.card * centered k (self k) (scrub k U (randomize k D))
  have h := abs_sub_le (0:ℝ) a (centered k (self k) D)
  rw [zero_sub,abs_neg,zero_sub,abs_neg] at h
  exact h.trans (add_le_add le_rfl (link k U D))

end

section

variable (U : ∀ i, Finset (Fin (dimension i)))

def SmallSet := ∃ B : Polynomial ℕ, ∀ᶠ i in atTop, 2^(U i).card ≤ B.eval i

def SecurityWithOmissions :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    (∀ i, Blind i (U i) (D i)) → negligible (fun i ↦ ENNReal.ofReal (adv i (D i)))

theorem public_bound (hl : Hard dimension) (hu : SmallSet U) (h : SecurityWithOmissions U)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (realGap i (D i))) := by
  obtain ⟨B,hB⟩ := hu
  let D' := fun i ↦ scrub i (U i) (randomize i (D i))
  have ht : Small D' (queryPoly (SparseFlip.budget P)) :=
    fun i ↦ gates i _ _ (SparseFlip.random_gates i P _ (hd i))
  have hz := NativeFlip.zero_to_ideal hl _ D' ht
  have hb := h _ D' ht (fun i ↦ blind i _ _)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (scaled B (negligible_ofReal_add hb hz)) SparseFlip.small_loss)
  filter_upwards [hB] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine (finite i (U i) (D i)).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem circular_iff (hl : Hard dimension) (hu : SmallSet U) :
    Circular ↔ SecurityWithOmissions U := by
  refine ⟨fun hc P D hd _ ↦ hc P D hd,?_⟩
  intro h P D hd
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (smaller i (D i)))
    (negligible_ofReal_add (public_bound U hl hu h P D hd) (NativeFlip.zero_to_ideal hl P D hd))

end

end FormalProof4FHE.LWE.GSWOneCircular.ErasedRows
