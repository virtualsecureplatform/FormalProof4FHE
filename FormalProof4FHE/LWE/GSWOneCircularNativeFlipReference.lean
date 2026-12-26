import FormalProof4FHE.LWE.GSWOneCircularNativeFlipCube

/-! # Comparing the public complement with random changes to the self-message -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open Tangent.Clique.Direct
open Tangent.Clique.Direct.Complement (applyTo publicMap flipRaw)
open Tangent.Clique.Direct.Complement.Single (gradient value)
open Interaction (Groups)
open Extrapolate (score delta)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "GroupN" => Finset (Fin (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)
open NativeSpan (flipAt capacity flipsGap flipCount)
local instance dim_ne (i : ℕ) : NeZero (dimension i) :=
  ⟨by rw [dim_formula]; positivity⟩
local notation "oneView" => Complement.Single.one (n := N) (fresh k) g pub

noncomputable def retryCost (i : ℕ) := 2 * ((count i:ℝ) * (1/2:ℝ)^retries i)

theorem retry_small : negligible (fun i ↦ ENNReal.ofReal (retryCost i)) := by
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (2 * rowPolynomial))
  intro i
  rw [retryCost,Polynomial.eval_mul,Polynomial.eval_ofNat,rowPolynomial_eval,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul 2,Nat.cast_ofNat,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

theorem guess_eq (s : Ks) (T : GroupN) : Tangent.Clique.guessAt s T = flipAt s T := by
  funext i
  by_cases h : i ∈ T <;> simp [Tangent.Clique.guessAt,flipAt,Parity.flipBy,Parity.combine,h]

theorem gap_eq (d : offer) (s : Ks) (T : GroupN) :
    Complement.gap (fresh k) g pub d s T = NativeSpan.change k d s (flipAt s T) := by
  rw [Complement.gap,NativeSpan.change,guess_eq,observe_blank,observe_mark]

theorem public_bound (d : offer) (T : GroupN) :
    |value (fresh k) g pub d T - score zeroView d| ≤
      retryCost k + 𝔼 s, |NativeSpan.change k d s (flipAt s T)| := by
  have he : |Complement.publicGap (fresh k) g pub d T - Complement.response (fresh k) g pub d T| ≤
      retryCost k := Complement.transfer g pub d (wideRadius k) (retries k) T
  have ha := abs_sub_le (Complement.publicGap (fresh k) g pub d T)
    (Complement.response (fresh k) g pub d T) 0
  simp only [sub_zero] at ha
  refine ha.trans (add_le_add he ?_)
  simp only [Complement.response,gap_eq]
  exact Finset.abs_expect_le _ _

theorem short_complement (d : offer) {r : ℕ} (hr : capacity k ≤ Nat.choose N r) :
    ∃ T : GroupN, T.card = r ∧
      |value (fresh k) g pub d T - score zeroView d| ≤ retryCost k + flipsGap k d r := by
  have hn : (Finset.univ.powersetCard r : Finset (GroupN)).Nonempty := by
    rw [← Finset.card_pos,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact (NativeSpan.capacity_pos k).trans_le hr
  obtain ⟨T,ht,hu⟩ := Finset.exists_min_image _ (fun T ↦
    𝔼 s, |NativeSpan.change k d s (flipAt s T)|) hn
  refine ⟨T,(Finset.mem_powersetCard.mp ht).2,(public_bound k d T).trans
    (add_le_add le_rfl ?_)⟩
  rw [flipsGap,Finset.expect_comm]
  exact Finset.le_expect hn hu

theorem zero_to_ideal (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal |score (zero (native i) (dimension i)
      (publicSamples i) (fresh i)) (d i) - score (GSWOneCircular.ideal (native i)
        (dimension i) (publicSamples i)) (d i)|) := by
  obtain ⟨δ,hδ,he⟩ := NativeSpan.uniform_labels hl P
  refine negligible_of_eventuallyLE ?_ hδ
  filter_upwards [he] with i hi
  apply ENNReal.ofReal_le_ofReal
  have h := hi (d i) (hd i) (blank i)
  simp only [observe_blank] at h
  refine le_trans ?_ ((Finset.abs_expect_le _ _).trans h)
  rw [Complement.zero_score,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
