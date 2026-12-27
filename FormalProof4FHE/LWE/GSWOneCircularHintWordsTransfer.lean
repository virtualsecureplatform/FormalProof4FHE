import FormalProof4FHE.LWE.GSWOneCircularAdaptiveWordsSecurity

/-! # A budget for tests chosen by a same-key observation -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintWords
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank difference)
open NativeHints (observeBody)
open RowShiftRank (phase)
open NativeAux (decision compressedView)
open AdaptiveWords (read Within)
open AdditiveColumns (change)
open Sketch (adaptive Tree)
open Sketch.Noisy (depth)

/-! ## Using a budget on the part selected after the first observation -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "offer" => ViewObserver k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "im" => HelperEntropy.Image k
local notation "bits" => NativeAux.bits k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock message)

def budget := N - (bits + 2*k)

theorem individual (D : offer) (s : Ks) :
    difference k D s s = |change (fresh k) (read k D) sig s| := by
  have hz : message k (blank k) s = 0 := by
    funext i
    simp [message,blank]
  simp only [difference,NativeHints.genuine_body,NativeHints.observe_body,hz,
    Matrix.mulVec_zero,observeBody,AdaptiveWords.score_eq,change]

theorem per_view (hk : 1 ≤ k) (D : offer) (ht : Within k (budget k) D) :
    (𝔼 s, difference k D s s ^ 2) ≤ (2:ℝ)^budget k / 2^N := by
  simp only [individual,sq_abs,Fintype.expect_eq_sum_div_card]
  have hc : Fintype.card (Ks) = 2^N := by simp [Bits]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (AdaptiveWords.sum_bound k hk _ D ht sig) (by positivity)

theorem select (hk : 1 ≤ k) (hn : bits+2*k ≤ N) (a : Ks → im) (D : im → offer)
    (h : ∀ j, Within k (budget k) (D j)) :
    (𝔼 s, difference k (D (a s)) s s) ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (CommonResponse.jensen _).trans ?_
  have ht := HintProfile.select a (fun j s ↦ difference k (D j) s s ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun j ↦ per_view k hk _ (h j))
  refine ht.trans_eq ?_
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,← pow_add,
    show bits + budget k = N-2*k by unfold budget; omega,
    ← ResponseSpread.arithmetic (by omega : 2*k ≤ N),mul_one_div]

end

/-! ## A distributional upper bound after fixing any short first observation -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "idx" => atRoot k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "O" => StoredParity.Circuit.View k
local notation "im" => HelperEntropy.Image k
local notation "bits" => NativeAux.bits k
local notation "reader" => NativeAux.Observer k

/-- The first observation can depend on the secret only through the label. -/
def Selected (D : reader) (δ : ℝ) : Prop :=
  ∀ (a : Ks → im) (u : im → O), (𝔼 s, difference k (D (u (a s))) s s) ≤ δ

theorem of_budget (hk : 1 ≤ k) (hn : bits + 2*k ≤ N) (D : reader)
    (h : ∀ y, Within k (budget k) (D y)) : Selected k D Half :=
  fun a u ↦ select k hk hn a (fun j ↦ D (u j)) (fun _ ↦ h _)

theorem simulated (hk : idx ≤ k) (z : Obs) (D : reader) {δ : ℝ} (h : Selected k D δ) :
    (𝔼 s, decision k D s (compressedView k hk s z)) ≤ δ := by
  refine (Finset.expect_le_expect fun s _ ↦ NativeAux.draw_decision k hk D s z).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (NativeAux.draw k hk) δ]
  apply Mini.Remix.Roll.Wet.supported
  intro Z hZ
  obtain ⟨a,u,hu⟩ := NativeAux.draw_short k hk Z hZ
  simp only [hu]
  exact h a (fun j ↦ save (u j+z))

end

section

open NativeAux (afterAffine SmallBoth)
open NativeHints (actualGap actual_le)
open Affine.Digits (active)

theorem compare (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : ViewObserver i) (δ : ℝ),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Selected i (afterAffine i D) δ → actualGap i D ≤ ε i + δ := by
  obtain ⟨e,he,ht⟩ := NativeAux.transfer hl P
  obtain ⟨b,hb,ha⟩ := NativeHints.affine_messages hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add he he) hb,?_⟩
  filter_upwards [ht,ha,Mini.Remix.smaller,OppositePlant.room] with i hh hm hk hr
  intro D δ hd hs
  let z : HelperEntropy.Observation i := (-(Affine.genuine i).1,0)
  let E := afterAffine i D
  have hx : SmallBoth i E (P.eval i) := NativeAux.combined_small i _ _ hd
  have hA := hh hk (fun _ ↦ z) (fun s ↦ NativeAux.second i E s s)
    (fun s ↦ hx.2 s s)
  have hB := hh hk (fun _ ↦ z) (fun s ↦ NativeAux.second i E s (blank i))
    (fun s ↦ hx.2 s (blank i))
  have hu : Fintype.card Unit ≤ 2^OppositePlant.allowance i := by
    rw [Fintype.card_unit]
    exact Nat.one_le_two_pow
  have hy := hm Unit (PairTranslation.fits i hr hu) (fun _ ↦ ())
    (fun _ ↦ NativeAux.affineColumns i (active i) (Affine.genuine i).1)
    (fun _ ↦ 0) (fun _ ↦ D) (fun _ ↦ hd)
  have hz : NativeAux.gap i z E ≤ e i + e i + δ := by
    refine le_trans ?_ (add_le_add (add_le_add hA hB) (simulated i hk z E hs))
    rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ ↦ NativeAux.four_terms _ _ _ _
  rw [add_right_comm]
  refine le_trans ?_ (add_le_add hz hy)
  simp only [NativeAux.gap,z,E,NativeAux.after_actual,add_zero,← Finset.expect_add_distrib,actualGap]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.HintWords
