import FormalProof4FHE.LWE.GSWOneCircularNativeHintsLinear
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLow

/-! # The remaining high gadget levels inside the reserved coordinates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k

section

local notation "R" => ZMod (modulus k)
local notation "M" => count k
local notation "W" => width k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index Products LinearPart
  product levelRow gadgetBlock signal_product at_level at_public message replaceMessage)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Y" => Fin (count k) → ZMod (modulus k)
local notation "Q" => StoredParity.signal (native k) pub
local notation "row" => publicColumn (native k) (n := N) (p := pub)

local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
def upperPart (T : Finset (Fin N)) (s : Ks) : Y :=
  -(stepSize • StoredParity.upper (cutoff k) (body k T s - Q s))

def lowerPart (T : Finset (Fin N)) (s : Ks) : Y :=
  -StoredParity.low (cutoff k) (body k T s - Q s)

theorem decomposition (T : Finset (Fin N)) (s : Ks) :
    Q s = body k T s + upperPart k T s + lowerPart k T s := by
  rw [upperPart,lowerPart,add_assoc,← neg_add,add_comm (_ • _),StoredParity.split]
  abel

theorem lower_bound (T : Finset (Fin N)) (s : Ks) (j : Fin M) :
    (mag (lowerPart k T s j)).natAbs ≤ GSWOneCircular.weight k := by
  rw [lowerPart,Pi.neg_apply,LatticeCrypto.centeredRepr_natAbs_neg]
  exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
    (Nat.mod_lt _ (by positivity)).le

theorem upper_apply (T : Finset (Fin N)) (s : Ks) (j : Fin M) :
    upperPart k T s j =
      -(stepSize * (((body k T s j - Q s j).val / 2^cutoff k : ℕ) : R)) := rfl

theorem upper_public (T : Finset (Fin N)) (s : Ks) (j : Fin pub) :
    upperPart k T s (row j) = 0 := by
  simp [upperPart,StoredParity.upper,public_eq]

theorem upper_elsewhere (T : Finset (Fin N)) (s : Ks) (i : Index k) (d : Fin Wg)
    (hi : ¬internal k T i) :
    upperPart k T s (levelRow k i d) = 0 := by
  rw [upper_apply k T s (levelRow k i d),level_eq k T s i d hi]
  simp

theorem upper_pair (T : Finset (Fin N)) (s : Ks) (i j : Fin N) (d : Fin Wg)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    upperPart k T s (levelRow k (i,j.succ) d) =
      if cutoff k ≤ d.val ∧ s i = true ∧ s j = true then -((2:R)^d.val) else 0 := by
  have h : internal k T (i,j.succ) := by simp [internal,hi,hj,hne]
  have hd : 2^d.val < modulus k := by
    conv_rhs => rw [show modulus k = 2^W by unfold modulus; rfl]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show d.val < W from d.isLt)
  have hv : ((2:R)^d.val).val = 2^d.val := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,ZMod.val_natCast_of_lt hd]
  rw [upper_apply k T s (levelRow k (i,j.succ) d),level_zero k T s _ d h,zero_sub,← signal_product,at_level]
  cases hs : s i <;> cases ht : s j <;>
    simp [product,Worst.PublicRelation.Lifted.factor,hs,ht,hv]
  by_cases he : cutoff k ≤ d.val
  · have hdv := pow_dvd_pow 2 he
    rw [ite_eq_left he,show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,← Nat.cast_mul,
      Nat.mul_div_cancel' hdv,Nat.cast_pow,Nat.cast_ofNat]
  rw [ite_eq_right he,Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (not_le.mp he))]
  simp

/-! ## Cost of omitting the low levels from internal products -/

noncomputable def penalty (i : ℕ) :=
  Reduction.loss (count i) (wideRadius i) (retries i) (GSWOneCircular.weight i)

theorem penalty_small : negligible (fun i ↦ ENNReal.ofReal (penalty i)) := by
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible GSWOneCircular.weight 0
  intro j
  simp

noncomputable def trial (d : ViewObserver k) (s : Ks) (v : Y) (A : Mask) :=
  Pr[= true | Noise >>= fun e ↦ d (save (A,binaryEmbed s ᵥ* A + v + e))].toReal

theorem body_formula (d : ViewObserver k) (s : Ks) (v : Y) :
    observeBody k d s v = 𝔼 A, trial k d s v A := by
  simp only [observeBody,Extrapolate.score,translated,Tangent.Twin.fixed,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,trial,
    expectation_pure,Prod.mk_add_mk,add_zero,add_right_comm _ v]

theorem erase_lower (d : ViewObserver k) (T : Finset (Fin N)) (s : Ks) :
    |observe k d s s - observeBody k d s (body k T s + upperPart k T s)| ≤ penalty k := by
  rw [genuine_body,decomposition k T s,body_formula,body_formula]
  apply PlantedMasks.uniform_bound
  intro A
  unfold trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ (lower_bound k T s) (fun b ↦ d (save (A,b))))

end

/-! ## The signed gap on the high internal levels -/

section

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index Products LinearPart
  product levelRow gadgetBlock signal_product at_level at_public message replaceMessage)
local notation "Y" => Fin (count k) → ZMod (modulus k)
noncomputable def internalGap (T : Finset (Fin N)) (d : ViewObserver k) :=
  |𝔼 s, (observeBody k d s (body k T s + upperPart k T s) -
    observeBody k d s (body k T s))|

theorem advantage_eq (d : ViewObserver k) :
    advantage g N pub (fresh k) d =
      |𝔼 s, (observe k d s s - observe k d s (blank k))| := by
  rw [← original,toZero,Worst.PublicRelation.Lifted.accepted,zero_score,Finset.expect_sub_distrib]
  simp only [observe_blank]
  simp only [observe_mark,id]

theorem residual_bound (T : Finset (Fin N)) (d : ViewObserver k) :
    |advantage g N pub (fresh k) d - internalGap k T d| ≤ penalty k + comparison k T d := by
  rw [advantage_eq,internalGap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  unfold comparison
  conv_rhs => lhs; rw [← Finset.expect_const (s := (Finset.univ : Finset Ks)) Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = a - c + (d - b) from fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (add_le_add (erase_lower k d T s) le_rfl)

theorem small_error (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card) :
    negligible (fun i ↦ ENNReal.ofReal (penalty i + comparison i (T i) (d i))) := by
  obtain ⟨ε,he,h⟩ := comparison_small hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add penalty_small he)
  filter_upwards [h,hT] with i hi ht
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (hi _ ht _ (hd i)))

theorem iff_internal (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (internalGap i (T i) (d i))) := by
  have he := small_error hl P d hd T hT
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (residual_bound i (T i) (d i))).1]
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h he)
  intro i
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (residual_bound i (T i) (d i))).2]

theorem circular_iff_internal (hl : Hard dimension) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (internalGap i (T i) (d i))) :=
  ⟨fun h P d hd ↦ (iff_internal hl P d hd T hT).mp (h P d hd),
   fun h P d hd ↦ (iff_internal hl P d hd T hT).mpr (h P d hd)⟩

/-! ## Security for observers invariant under the internal high shifts -/

noncomputable def response (d : ViewObserver k) (A : Mask) (b : Y) :=
  Pr[= true | d (save (A,b))].toReal

def Invariant (T : Finset (Fin N)) (d : ViewObserver k) :=
  ∀ (s : Ks) (A : Mask) (b : Y), response k d A (b + upperPart k T s) = response k d A b

theorem shift_eq (T : Finset (Fin N)) (d : ViewObserver k) (hd : Invariant k T d) (s : Ks)
    (v : Y) : observeBody k d s (v + upperPart k T s) = observeBody k d s v := by
  rw [body_formula,body_formula]
  apply Finset.expect_congr rfl
  intro A _
  rw [trial,trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext e
  rw [← add_assoc,add_right_comm _ (upperPart k T s)]
  exact hd s A _

theorem vanish (T : Finset (Fin N)) (d : ViewObserver k) (hd : Invariant k T d) :
    internalGap k T d = 0 := by
  simp [internalGap,shift_eq k T d hd]

theorem invariant_secure (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card)
    (h : ∀ᶠ i in atTop, Invariant i (T i) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  rw [iff_internal hl P d hd T hT]
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [h] with i hi
  simp [vanish i (T i) (d i) hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
