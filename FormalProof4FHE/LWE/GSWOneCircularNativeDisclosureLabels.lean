import FormalProof4FHE.LWE.GSWOneCircularNativeDisclosureForce

/-! # Disclosing an arbitrary summary of the orientation vector -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDisclosure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open Extrapolate (score)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open NativeOrientation (pivot select act normal unpacked present unpacked_act charge prepend)
open NativePivot (low write swap place change turn revise)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open NativeHints (translated)

/-! ## Bounding both branches by ordinary LWE with a selected observer -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1

local notation "zeroBatch" => Tangent.Twin.fixed (fresh k) (count k)
local notation "channel" => Bits (dimension k) → Bits (dimension k)

local notation "Family" => Bits (dimension k) → ViewObserver k
open Parity (combine)

open NativeOrientation (shiftedMean rawMean maskedGap unpacked_gap)

noncomputable def mean (u : channel) (d : Family) :=
  𝔼 s, score (zeroBatch s) (showBits k d ∘ present k (u s))

def Paid (u : channel) (d : Family) (ε : ℝ) :=
  ∀ b, (𝔼 s, deviation k s (post k b (d (combine (u s) b)))) ≤ ε

theorem mean_bound (u : channel) (d : Family) {ε : ℝ} (h : Paid k u d ε) :
    |mean k u d - score uniformView (showBits k d ∘ unpacked k)| ≤ δ + ε := by
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty
    (score uniformView (showBits k d ∘ unpacked k))]
  rw [mean,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans
    ((Finset.expect_le_expect (fun s _ ↦ compare k s (u s) d)).trans ?_)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_comm]
  exact add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty (fun b _ ↦ h b))

theorem raw_eq (d : Family) : rawMean k (showBits k d) = mean k (fun _ ↦ blank k) d := by
  have he (x : Ks) : combine (blank k) x = x := by
    funext i
    simp [Parity.combine,blank]
  simp only [rawMean,mean,Function.comp_def,present,he]

theorem finite (d : Family) {ε : ℝ} (h₁ : Paid k id d ε)
    (h₀ : Paid k (fun _ ↦ blank k) d ε) :
    advantage g N pub (fresh k) (showBits k d ∘ unpacked k) ≤
      NativeFlip.retryCost k + ((δ + ε) + (δ + ε)) := by
  have hh : maskedGap k (showBits k d) ≤ (δ + ε) + (δ + ε) := by
    rw [maskedGap,raw_eq]
    refine (abs_sub_le _ _ _).trans (add_le_add (mean_bound k id d h₁) ?_)
    rw [abs_sub_comm]
    exact mean_bound k _ _ h₀
  have hm := (le_abs_self _).trans (unpacked_gap k (showBits k d))
  linarith

abbrev Families := ∀ i, Bits (dimension i) → ViewObserver i
abbrev Bounded (P : Polynomial ℕ) (d : Families) := NativeMeasure.Budget P d

def Safe (d : Families) := negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (showBits i (d i) ∘ unpacked i)))

theorem safe_of_paid (d : Families) {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Paid i id (d i) (ε i) ∧ Paid i (fun _ ↦ blank i) (d i) (ε i)) :
    Safe d := by
  have hh := negligible_ofReal_add NativePivot.unit_loss he
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add NativeFlip.retry_small (negligible_ofReal_add hh hh))
  filter_upwards [h] with i hi
  exact ENNReal.ofReal_le_ofReal (finite i (d i) hi.1 hi.2)

end

/-! ## Any summary that leaves enough entropy in the orientation vector -/

section

variable (k : ℕ)
local notation "N" => dimension k

open Parity (combine)

open NativeHints (reserve)
open HelperEntropy (remaining)

def labelView {I : ℕ → Type} (L : ∀ i, Bits (dimension i) → I i)
    (d : ∀ i, I i → ViewObserver i) : Families := fun i ↦ d i ∘ L i

theorem by_card (hl : Hard dimension) {I : ℕ → Type} [∀ i, Fintype (I i)]
    (L : ∀ i, Bits (dimension i) → I i)
    (hL : ∀ᶠ i in atTop, 2 * Fintype.card (I i) ≤ NativeHints.budget i)
    (P : Polynomial ℕ) (d : ∀ i, I i → ViewObserver i) (hd : NativeMeasure.Budget P d) :
    Safe (labelView L d) := by
  obtain ⟨ε,he,h⟩ := NativeHints.stored_bound hl (NativeOrientation.charge + P)
  refine safe_of_paid _ he ?_
  filter_upwards [h,hL] with i hi hi'
  have hh (u : Bits (dimension i) → Bits (dimension i)) : Paid i u (labelView L d i) (ε i) := by
    intro b
    refine hi (I i) hi' (fun s ↦ L i (combine (u s) b)) (fun _ ↦ 0)
      (fun a ↦ post i b (d i a)) ?_
    intro a
    rw [Polynomial.eval_add]
    exact post_size i _ _ (hd i _)
  exact ⟨hh id,hh _⟩

theorem room : ∀ᶠ i in atTop, reserve i ≤ dimension i := by
  filter_upwards [NativeHints.room 1] with i hi
  rw [dim_formula]
  omega

theorem enough_labels (h : reserve k ≤ N) (c : ℕ) (hc : c ≤ 2^(N - reserve k)) :
    2 * c ≤ NativeHints.budget k := by
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← pow_succ',NativeHints.budget,remaining]
  apply Nat.pow_le_pow_right (by decide)
  unfold reserve at *
  omega

/-- A single, arbitrary summary of the actual orientation vector may
retain almost n bits. The circuits can depend on the full summary. -/
theorem labels (hl : Hard dimension) {I : ℕ → Type} [∀ i, Fintype (I i)]
    (L : ∀ i, Bits (dimension i) → I i)
    (hL : ∀ᶠ i in atTop, Fintype.card (I i) ≤ 2^(dimension i - reserve i))
    (P : Polynomial ℕ) (d : ∀ i, I i → ViewObserver i) (hd : NativeMeasure.Budget P d) :
    Safe (labelView L d) := by
  refine by_card hl L ?_ P d hd
  filter_upwards [room,hL] with i hi hi'
  exact enough_labels i hi _ hi'

theorem arbitrary_bits (hl : Hard dimension) (r : ℕ → ℕ)
    (hr : ∀ᶠ i in atTop, r i + reserve i ≤ dimension i)
    (L : ∀ i, Bits (dimension i) → Bits (r i))
    (P : Polynomial ℕ) (d : ∀ i, Bits (r i) → ViewObserver i) (hd : NativeMeasure.Budget P d) :
    Safe (labelView L d) := by
  refine labels hl L ?_ P d hd
  filter_upwards [hr] with i hi
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem reserve_small (c : ℕ) : ∀ᶠ i in atTop, c * reserve i ≤ dimension i := by
  filter_upwards [NativeHints.room c] with i hi
  rw [dim_formula]
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDisclosure
