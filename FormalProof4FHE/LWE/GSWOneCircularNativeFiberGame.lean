import FormalProof4FHE.LWE.GSWOneCircularNativeFiberDensity

/-! # A common response and two sets of eligible secrets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFiber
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
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "half" => (1/2:ℝ)^k

local notation "im" => HelperEntropy.Image k
local notation "budget" => NativeHints.budget k
local notation "loss" => NativeHints.loss k
local notation "Fee" => (Fintype.card (Bits (dimension k)) : ℝ)

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Store" => StoredParity.Circuit.View k
local notation "Rate" => Bits (dimension k) → ViewObserver k
open NativeOrbit (actual contrast key reference responseDiff Secure Views Near)
open HelperEntropy (modulus_split)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "rootIndex" => atRoot k
local notation "Prj" => HelperEntropy.Projection k
local notation "Hub" => HelperEntropy.Base k
open NativeOffset (Apart perturbed independent Positions genuine sample loose finish independentKey)
open NativeOrbit (Close as_expectation)
open NativeLabel (sample_score reading reading_range mean)
open NativeOffset (altered Offsets)

open NativeBasis (pin fixed zeroIndex oneIndex label fixed_score readAt)

open HelperEntropy (remaining space)
local notation "FTest" => Bits (dimension k) → HelperEntropy.Projection k → ℝ

def target (real : Bool) (_ : Ks) : im :=
  NativeBasis.basis (if real then zeroIndex k else oneIndex k)

/-- The response always uses row zero. Only the subset sum required
of the secret will depend on the branch. -/
noncomputable def test (hk : rootIndex ≤ k) (d : Rate) : FTest :=
  fun s C ↦ 𝔼 Y : Hub, reading k hk (d s) s (C * Y) (NativeBasis.basis (zeroIndex k) ᵥ* Y)

theorem test_range (hk : rootIndex ≤ k) (d : Rate) (s : Ks) (C : Prj) :
    |test k hk d s C| ≤ 1 := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun Y _ ↦ ?_)
  have hr := reading_range k hk (d s) s (C*Y) (NativeBasis.basis (zeroIndex k) ᵥ* Y)
  exact (abs_of_nonneg hr.1).trans_le hr.2

theorem active (hk : rootIndex ≤ k) (real : Bool) (d : Rate) (s : Ks)
    (hs : ∃ i, s i = true) :
    score (fixed k hk real s) (d s) =
      𝔼 C : Prj, test k hk d s
        (pin (binaryEmbed s) (Pi.single hs.choose 1) (target k real s) C) := by
  rw [fixed_score k hk real s (d s) hs]
  cases real
  · exact swap _ _ _ (zeroIndex k) (oneIndex k) (Ne.symm (NativeBasis.different k))
  rfl

theorem price (hs : (k+1)^5 ≤ remaining k) :
    Real.sqrt ((Fintype.card (im):ℝ) / Fee) ≤ loss := by
  have hb : (1:ℝ) ≤ budget := by
    unfold NativeHints.budget
    exact_mod_cast (show 1 ≤ 2^remaining k from Nat.one_le_pow _ _ (by decide))
  apply Real.sqrt_le_sqrt
  rw [show Fee = (2:ℝ)^N by simp [Bits]]
  exact le_trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hb) (by positivity)) (NativeHints.budget_le k hs)

theorem rate (real : Bool) (d : Rate) (hk : rootIndex ≤ k) (hs : (k+1)^5 ≤ remaining k) :
    |(𝔼 s, score (fixed k hk real s) (d s)) -
      conditioned (target k real) (test k hk d)| ≤ half + loss := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_
    ((distance (target k real) (test k hk d) (test_range k hk d)).trans (price k hs)))
  rw [planted,← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,
    Finset.sum_eq_single (emptyKey N)]
  · have he : ¬ ∃ i, emptyKey N i = true := by simp [emptyKey]
    rw [dite_eq_right he,sub_zero,abs_div,abs_of_nonneg (show 0 ≤ Fee from Nat.cast_nonneg _),
      show Fee = (2:ℝ)^N by simp [Bits]]
    have hn : k ≤ N := by
      rw [dim_formula]
      exact (Nat.le_succ k).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    rw [div_pow,one_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [as_expectation]
    have hh : ∀ (p : ProbComp (Store)) (a : offer),
        |expectation p (fun y ↦ Sketch.accept (a y))| ≤ 1 := by
      intro p a
      have hp : 0 ≤ expectation p (fun y ↦ Sketch.accept (a y)) :=
        (expectation_const p 0).symm.le.trans (Span.mono_E _ fun _ ↦ ENNReal.toReal_nonneg)
      rw [abs_of_nonneg hp]
      exact (Span.mono_E _ fun _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top
        probOutput_le_one).trans_eq (expectation_const _ _)
    exact hh (fixed k hk real (emptyKey N)) (d (emptyKey N))
  · intro s _ h
    have hi := available h
    rw [dite_eq_left hi,active k hk real d s hi,sub_self]
  · simp

noncomputable def value (real : Bool) (d : offer) :=
  if hk : rootIndex ≤ k then conditioned (target k real) (test k hk (fun _ ↦ d))
  else 0

noncomputable def gap (d : offer) := |value k true d - value k false d|

theorem close (d : offer) (hk : rootIndex ≤ k) (hs : (k+1)^5 ≤ remaining k) :
    |NativeBasis.gap k d - gap k d| ≤ (half + loss) + (half + loss) := by
  have hb (real : Bool) :
      |NativeLabel.mean k (NativeBasis.view real k) d - value k real d| ≤ half + loss := by
    rw [NativeLabel.mean,NativeBasis.view,value,dite_eq_left hk,dite_eq_left hk]
    exact rate k real (fun _ ↦ d) hk hs
  unfold NativeBasis.gap gap
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hb true) (hb false))

def Stable := ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i),
  Small d P → negligible (fun i ↦ ENNReal.ofReal (gap i (d i)))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Stable := by
  rw [NativeBasis.circular_iff hl]
  have hh := negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible NativeHints.loss_small
  constructor
  · intro h P d hd
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P d hd)
      (negligible_ofReal_add hh hh))
    filter_upwards [smaller,space] with i hk hs
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp (close i (d i) hk hs)).1]
  intro h P d hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P d hd)
    (negligible_ofReal_add hh hh))
  filter_upwards [smaller,space] with i hk hs
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_le.mp (close i (d i) hk hs)).2]

end FormalProof4FHE.LWE.GSWOneCircular.NativeFiber
