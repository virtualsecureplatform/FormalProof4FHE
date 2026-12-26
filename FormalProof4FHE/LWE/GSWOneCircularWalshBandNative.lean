import FormalProof4FHE.LWE.GSWOneCircularWalshBandComparison

/-! # Mean acceptance at native fresh parameters -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshBand

open Prediction
open Parity (walsh combine)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open NativeBias (pay payoff uniform_average iid_average Transfer)
open NativeCube (depend lift_bound)
open Extrapolate (score)

/-! ## Middle contribution at the native dimensions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k
local notation "im" => HelperEntropy.Image k
local notation "Test" => (Fin N → im) → im → Bits N → ℝ
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "extra" => 64 * (NativeAux.bits k + k + 1) ≤ N/5
local notation "low" => NativeCube.lowBits k (height k)
local notation "origin" => stamp g pub (blank k)
local notation "nativeSample" => ProbComp.sampleIID (count k) (NativeBias.coins
  (dimension (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshSample" => ProbComp.sampleIID (count k) (fresh k)

theorem eventually_extra :
    ∀ᶠ i in atTop, 64 * (NativeAux.bits i + i + 1) ≤ dimension i/5 := by
  filter_upwards [NativeHints.room 160] with i hi
  unfold NativeHints.reserve at hi
  rw [dim_formula,NativeAux.bits]
  omega

theorem scale_cancel :
    (Fintype.card im : ℝ) * (1/2:ℝ)^(NativeAux.bits k + k) = Half := by
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc,← mul_pow]
  norm_num

noncomputable def average (hk : ScaleOK) (D : Family) (L : Test → ℝ) :=
  𝔼 c, expectation (nativeSample) fun x ↦ expectation (freshSample) fun e ↦
    L (payoff k hk origin D c x e)

theorem pointwise (hk : ScaleOK) (D : Family) (L R : Test → ℝ) {ε : ℝ}
    (h : ∀ c x e, |L (payoff k hk origin D c x e) - R (payoff k hk origin D c x e)| ≤ ε) :
    |average k hk D L - average k hk D R| ≤ ε :=
  uniform_average _ _ fun c ↦ iid_average _ _ _ fun x _ ↦ iid_average _ _ _ fun e _ ↦ h c x e

noncomputable def term (hk : ScaleOK) (D : Family) :=
  average k hk D (fun J ↦ contrast low (retained J))

theorem term_error (hk : ScaleOK) (hr : readyAt) (ha : extra) (D : Family) :
    |average k hk D (contrast low) - term k hk D| ≤ Half + Half := by
  have hh : 2 ≤ 2^height k := by
    refine le_trans ?_ hr.moment
    have := hr.positive
    nlinarith
  refine pointwise k hk D _ _ fun c x e ↦ ?_
  refine (tails _ (NativeCube.representative k _) (exponent k) _ hh ha
    (fun _ _ ↦ pay_le k D _)).trans_eq ?_
  rw [mul_add,scale_cancel]

theorem term_bound (hk : ScaleOK) (hr : readyAt) (D : Family)
    (hd : ∀ X, Fits (reserve k) (pay k D X)) :
    |term k hk D| ≤ Half := by
  have hz : average k hk D (fun _ ↦ 0) = 0 := by
    simp only [average,expectation_const,Finset.expect_const Finset.univ_nonempty]
  conv_lhs => rw [← sub_zero (term _ _ _),← hz]
  refine pointwise k hk D _ _ fun c x e ↦ ?_
  rw [sub_zero]
  refine (fits_bound _ (NativeCube.representative k _) (exponent k) _
    hr.moment hr.positive hr.sample hr.count
    (fun _ _ ↦ pay_le k D _) (fun _ _ ↦ hd _)).trans_eq (scale_cancel k)

theorem average_eq (hk : ScaleOK) (D : Family) :
    average k hk D (contrast low) =
      (𝔼 s, depend k (height k) hk origin D s) -
        𝔼 s, NativeBias.benchmark k hk origin (D s) := by
  simp_rw [depend,NativeBias.independent_formula k hk _ origin D]
  conv_rhs =>
    lhs
    rw [Finset.expect_comm]
  conv_rhs =>
    rhs
    rw [Finset.expect_comm]
  simp only [average,contrast,← HelperEntropy.exchange,SquaredBias.expectation_sub,
    Finset.expect_sub_distrib]

end

/-! ## Comparison in both directions for a family of stored observers -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Price" => HelperEntropy.charge k
local notation "Half" => (1/2:ℝ)^k
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "extra" => 64 * (NativeAux.bits k + k + 1) ≤ N/5
local notation "origin" => stamp g pub (blank k)

theorem four_point (a b c d : ℝ) :
    |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

noncomputable def signed (D : Family) :=
  (𝔼 s, observe k (D s) s (blank k)) - 𝔼 s, score uniformView (D s)

theorem estimate (hk : ScaleOK) (hr : readyAt) (ha : extra) {a : ℕ} {ε δ : ℝ}
    (h : Transfer k hk a ε) (D : Family) (hd : ∀ s, Mixture S (D s) a)
    (hu : ∀ s, |NativeBias.benchmark k hk origin (D s) - score uniformView (D s)| ≤ δ) :
    |signed k D - term k hk D| ≤ (ε + Price + δ) + (Half + Half) := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (term_error k hk hr ha D))
  rw [signed,average_eq]
  refine (four_point _ _ _ _).trans (add_le_add ?_ ?_)
  · refine uniform_average _ _ fun s ↦ ?_
    rw [NativeHints.as_message]
    refine (abs_sub_le _ _ _).trans (add_le_add (h s origin (D s) (hd s)) ?_)
    rw [abs_sub_comm]
    exact lift_bound k _ hk hr.offset origin D s
  rw [abs_sub_comm]
  exact uniform_average _ _ hu

theorem transfer (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hi : atRoot i ≤ i) (D : Bits (dimension i) → ViewObserver i),
        (∀ s, Mixture (StoredParity.Circuit.wires i) (D s) (P.eval i)) →
        |signed i D - term i hi D| ≤ ε i := by
  obtain ⟨ε,he,hx⟩ := NativeBias.transfer hl P
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels hl P
  have hn := DiscreteGaussianTail.half_pow_negligible
  have hd := negligible_ofReal_add (negligible_ofReal_add he hn) hδ
  have ht := negligible_ofReal_add (negligible_ofReal_add he HelperEntropy.charge_small) hd
  refine ⟨_,negligible_ofReal_add ht (negligible_ofReal_add hn hn),?_⟩
  filter_upwards [hx,hu,NativeBias.capacity,ready,eventually_extra] with i hi ha hc hr hy
  intro hk D hd
  exact estimate i hk hr hy (hi hk) D hd fun s ↦
    NativeBias.fixed_gap i hk hc (hi hk) (D s) (hd s) (blank i) (ha _ (hd s) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshBand
