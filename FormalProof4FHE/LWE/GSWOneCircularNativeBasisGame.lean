import FormalProof4FHE.LWE.GSWOneCircularNativeBasisPin

/-! # Two rows of a common matrix in the stored key game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBasis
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

/-! ## Two public row indices for the projected responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "D" => dimension (atRoot k)

local notation "im" => HelperEntropy.Image k
local notation "M₀" => count (atRoot k)+count (atRoot k)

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
local notation "RingAt" => ZMod (modulus (atRoot k))
local notation "Middle" => Matrix (Fin N) (Fin (M₀)) (ZMod (modulus (atRoot k)))
local notation "LabelMap" => Bits (dimension k) → (Middle) → im → im
local notation "Prj" => HelperEntropy.Projection k
local notation "Hub" => HelperEntropy.Base k
open NativeOffset (Apart perturbed independent Positions genuine sample loose finish independentKey)
open NativeOrbit (Close as_expectation)
local notation "slot" => Fin (dimension (atRoot k))
open NativeLabel (sample_score reading reading_range mean)
open NativeOffset (altered Offsets)

def oneIndex : slot := ⟨1,by
  rw [dim_formula]
  have h : 0 < (atRoot k + 1)^5 := by positivity
  omega⟩

def zeroIndex : slot := ⟨0,by rw [dim_formula]; positivity⟩

theorem different : zeroIndex k ≠ oneIndex k := by
  intro h
  have : (0:ℕ) = 1 := congrArg Fin.val h
  contradiction

def shift (real : Bool) : LabelMap :=
  fun _ _ z ↦ label (oneIndex k) real z - z

theorem shift_eq : shift k true = 0 := by
  funext s X z
  simp [shift,label]

theorem good (s : Ks) : NativeLabel.Good (shift k false s) := by
  intro X z hz
  let i := oneIndex k
  have ha : Apart z (basis i) := by
    obtain ⟨l,hl⟩ := NativeLabel.usual z hz i
    rcases hl with he|⟨hne,hu⟩
    · refine ⟨basis i,?_,?_⟩
      · rw [he,zero_dotProduct]
      rw [dot_basis,basis_self]
    apply NativeLabel.apart_of_unit _ _ _ (NativeLabel.tangent_zero l i z (Or.inr hu))
    rw [NativeLabel.tangent_dot,basis_self,basis_other hne]
    simp
  obtain ⟨v,hv,hb⟩ := ha
  change Apart z (basis i - z)
  exact ⟨v,hv,by rw [sub_dotProduct,hv,hb,sub_zero]⟩

/-- The two samplers share all masks. For a nonempty secret their
projected responses are respectively rows zero and one of Y. -/
noncomputable def fixed (hk : rootIndex ≤ k) (real : Bool) : Seen := fun s ↦
  if hs : ∃ l, s l = true then do
    let C ← $ᵗ Prj
    let Y ← $ᵗ Hub
    let W₀ := pin (binaryEmbed s) (Pi.single hs.choose 1) (basis (zeroIndex k)) C
    let X ← finish k hk (W₀ * Y) (Y.row (if real then zeroIndex k else oneIndex k))
    return save (X + mark s)
  else sample k hk (shift k real) s

theorem fixed_score (hk : rootIndex ≤ k) (real : Bool) (s : Ks) (d : offer)
    (hs : ∃ l, s l = true) :
    score (fixed k hk real s) d =
      readAt (binaryEmbed s) (Pi.single hs.choose 1) (reading k hk d s)
        (basis (zeroIndex k)) (label (oneIndex k) real (basis (zeroIndex k))) := by
  rw [fixed,dite_eq_left hs]
  cases real <;>
    simp only [as_expectation,readAt,reading,label,basis,single_vecMul,one_smul,
      Bool.false_eq_true,ite_false,ite_true,
      SquaredBias.expectation_bind_nested,expectation_pure,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem fixed_bound (hk : rootIndex ≤ k) (real : Bool) (s : Ks) (d : offer) :
    |score (sample k hk (shift k real) s) d - score (fixed k hk real s) d| ≤
      NativeLabel.error D := by
  by_cases hs : ∃ l, s l = true
  · have hu : (binaryEmbed s : Fin N → RingAt) ⬝ᵥ Pi.single hs.choose 1 = 1 := by
      simp [dotProduct_single,binaryEmbed,hs.choose_spec]
    have hq : ∃ j, modulus rootIndex = 2^j := ⟨width rootIndex,by unfold modulus; rfl⟩
    rw [sample_score,fixed_score k hk real s d hs,NativeLabel.error]
    exact (normalize_le hq _ _ hu _ (reading_range k hk d s) real _ _ (different k)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  rw [fixed,dite_eq_right hs,sub_self,abs_zero,NativeLabel.error]
  positivity

end

/-! ## Switching two rows of the same projected base -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
open NativeOrbit (actual contrast key reference responseDiff Secure Views Near)
open HelperEntropy (modulus_split)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeOffset (Apart perturbed independent Positions genuine sample loose finish independentKey)
open NativeOrbit (Close as_expectation)
open NativeLabel (sample_score reading reading_range mean)
open NativeOffset (altered Offsets)

noncomputable def view (real : Bool) : Views := fun i ↦
  if h : atRoot i ≤ i then fixed i h real else reference i

theorem fixed_close (hl : Hard dimension) : Close (view false) reference := by
  intro P
  have ha := NativeLabel.close hl (fun i ↦ shift i false)
    (Eventually.of_forall fun i s ↦ good i s)
  obtain ⟨ε,he,ht⟩ := ha P
  refine ⟨_,negligible_ofReal_add NativeLabel.error_small he,?_⟩
  filter_upwards [smaller,ht] with i hk hi
  intro s d hd
  have hh := hi s d hd
  rw [altered,dite_eq_left hk] at hh
  rw [view,dite_eq_left hk]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hh)
  rw [abs_sub_comm]
  exact fixed_bound i hk false s d

noncomputable def fromReal (d : offer) := |score realView d - mean k (view true k) d|
noncomputable def toIdeal (d : offer) := |mean k (view false k) d - score uniformView d|
noncomputable def gap (d : offer) := |mean k (view true k) d - mean k (view false k) d|

theorem real_small (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (fromReal i (d i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (NativeLabel.lifted_small hl P d hd) NativeLabel.error_small)
  filter_upwards [smaller] with i hk
  apply ENNReal.ofReal_le_ofReal
  rw [fromReal,NativeLabel.liftedGap]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [NativeLabel.mean,NativeLabel.mean,altered,view,dite_eq_left hk,dite_eq_left hk,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  simpa only [shift_eq,Pi.zero_apply] using! fixed_bound i hk true s (d i)

theorem ideal_small (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (toIdeal i (d i))) := by
  obtain ⟨ε,he,ht⟩ := fixed_close hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [toIdeal,NativeLabel.mean]
  conv_lhs =>
    arg 1
    rhs
    rw [← Finset.expect_const (ι := Bits (dimension i)) Finset.univ_nonempty
      (score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (d i))]
  exact uniform_average _ _ fun s ↦ hi s _ (hd i)

def Stable := ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i),
  Small d P → negligible (fun i ↦ ENNReal.ofReal (gap i (d i)))

theorem close_ideal (d : offer) :
    abs (|score realView d - score uniformView d| - gap k d) ≤
      fromReal k d + toIdeal k d := by
  unfold gap
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [toIdeal,abs_sub_comm]

theorem circular_iff (hl : Hard dimension) : Circular ↔ Stable := by
  constructor
  · intro h P d hd
    refine negligible_of_le ?_ (negligible_ofReal_add (NativeFlip.real_to_ideal hl h P d hd)
      (negligible_ofReal_add (real_small hl P d hd) (ideal_small hl P d hd)))
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp (close_ideal i (d i))).1]
  intro h P d hd
  have hu := negligible_ofReal_add (h P d hd)
    (negligible_ofReal_add (real_small hl P d hd) (ideal_small hl P d hd))
  refine negligible_of_le ?_ (negligible_ofReal_add hu (NativeFlip.zero_to_ideal hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (zero _ _ _ _) _)]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp (close_ideal i (d i))).2

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBasis
