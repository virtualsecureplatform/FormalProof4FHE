import FormalProof4FHE.LWE.GSWOneCircularNativeSpanCenter

/-! # The full security gap equals a centered diagonal up to negligible error -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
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

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

noncomputable def diagonal (d : offer) :=
  if hk : atRoot k ≤ k then |𝔼 s, center k hk d s s| else 0

theorem uniform_labels (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i,
      Mixture (StoredParity.Circuit.wires i) d (P.eval i) → ∀ t,
      (𝔼 s, |observe i d s t -
        Extrapolate.score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) d|) ≤
          δ i := by
  obtain ⟨δ,hδ,h⟩ := stored_bound hl P
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,HelperEntropy.space] with i hi hs
  intro d hd t
  have hc : 2 * Fintype.card Unit ≤ NativeHints.budget i := by
    have hu : 1 ≤ remaining i := (show 0 < (i+1)^5 by positivity).trans_le hs
    simpa only [Fintype.card_unit,mul_one,pow_one,NativeHints.budget] using
      Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  simp_rw [as_message]
  exact hi Unit hc (fun _ ↦ ()) (fun _ ↦ stamp (native i) (publicSamples i) t)
    (fun _ ↦ d) (fun _ ↦ hd)

theorem conditional_error {m : ℕ} {ε : ℝ} (hk : atRoot k ≤ k)
    (h : NativeRounds.Transfer k hk m ε) (d : offer) (hd : Mixture S d m)
    (u : Ks → Ks) : (𝔼 s, |observe k d s (u s) - entry k hk d s (u s)|) ≤ ε := by
  simp_rw [as_message]
  exact h (fun s ↦ stamp g pub (u s)) (fun _ ↦ d) (fun _ ↦ hd)

theorem mean_error {m : ℕ} {ε δ : ℝ} (hk : atRoot k ≤ k) (h : NativeRounds.Transfer k hk m ε)
    (d : offer) (hd : Mixture S d m)
    (hv : ∀ t, (𝔼 s, |observe k d s t - Extrapolate.score uniformView d|) ≤ δ) (t : Ks) :
    |(𝔼 s, entry k hk d s t) - Extrapolate.score uniformView d| ≤ ε + δ := by
  refine le_trans ?_ (add_le_add (conditional_error k hk h d hd (fun _ ↦ t)) (hv t))
  rw [← Finset.expect_add_distrib]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (s := Finset.univ (α := Ks))
    Finset.univ_nonempty (Extrapolate.score uniformView d)]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [abs_sub_comm (observe k d s t) (entry k hk d s t)]
  exact abs_sub_le _ _ _

theorem difference_map {m : ℕ} {ε δ : ℝ}
    (hk : atRoot k ≤ k) (h : NativeRounds.Transfer k hk m ε)
    (d : offer) (hd : Mixture S d m)
    (hv : ∀ t, (𝔼 s, |observe k d s t - Extrapolate.score uniformView d|) ≤ δ)
    (u : Ks → Ks) :
    (𝔼 s, |(observe k d s (u s) - observe k d s (blank k)) - center k hk d s (u s)|) ≤
      ε + δ + (ε + δ) := by
  have hh := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ mean_error k hk h d hd hv (u s))
  refine le_trans ?_ (add_le_add
    (add_le_add (conditional_error k hk h d hd u) (hv (blank k))) hh)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [center]
  calc
    _ = |(observe k d s (u s) - entry k hk d s (u s)) -
          (observe k d s (blank k) - Extrapolate.score uniformView d) +
          ((𝔼 t, entry k hk d t (u s)) - Extrapolate.score uniformView d)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)

theorem difference_error {m : ℕ} {ε δ : ℝ}
    (hk : atRoot k ≤ k) (h : NativeRounds.Transfer k hk m ε)
    (d : offer) (hd : Mixture S d m)
    (hv : ∀ t, (𝔼 s, |observe k d s t - Extrapolate.score uniformView d|) ≤ δ) :
    (𝔼 s, |(observe k d s s - observe k d s (blank k)) - center k hk d s s|) ≤
      ε + δ + (ε + δ) :=
  difference_map k hk h d hd hv id

theorem diagonal_error (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal |advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (d i) - diagonal i (d i)|) := by
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hm⟩ := uniform_labels hl P
  have h := negligible_ofReal_add he hδ
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h h)
  filter_upwards [smaller,hu,hm] with i hi ht ha
  apply ENNReal.ofReal_le_ofReal
  rw [advantage_eq,diagonal,dite_eq_left hi]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (difference_error i hi (ht hi) _ (hd i) (ha _ (hd i)))

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
