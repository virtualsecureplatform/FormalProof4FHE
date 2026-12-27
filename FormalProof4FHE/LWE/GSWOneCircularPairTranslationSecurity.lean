import FormalProof4FHE.LWE.GSWOneCircularPairTranslationStability

/-! # The full fresh-key game under arbitrary source-preserving translations -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairTranslation
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample)
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open Extrapolate (score)
open SimultaneousKeys (seeds generate)
open ZeroResponse (projected)
open OppositePlant (plant planted)
open PlantedMasks (delta)

/-! ## Translations realizing the original fresh ciphertext at the source key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

def Legal (s : Ks) (z : Obs) := z.2 = binaryEmbed s ᵥ* z.1 + sig s

theorem translate (s : Ks) (z : Obs) (h : Legal k s z) (A : Mask) (e : Y) :
    (A,binaryEmbed s ᵥ* A + e) + z =
      (A + z.1,binaryEmbed s ᵥ* (A+z.1) + sig s + e) := by
  refine Prod.ext rfl ?_
  change binaryEmbed s ᵥ* A + e + z.2 = _
  rw [h,vecMul_add]
  abel_nf

theorem law_eq (s : Ks) (z : Obs) (h : Legal k s z) :
    evalDist (testLaw s z) = evalDist (SimultaneousKeys.actual k s) := by
  simp only [NativeHints.translated,Tangent.Twin.fixed,SimultaneousKeys.actual,
    fixedRealView,GSWBinaryRandomization.realView,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (Equiv.addRight z.1)
    (Equiv.addRight z.1).bijective]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun e ↦ ?_
  rw [translate k s z h]
  rfl

noncomputable def advantageAt (s : Ks) (D : offer) :=
  score (SimultaneousKeys.actual k s) D - score idealView D

theorem gap_eq (s : Ks) (z : Obs) (D : offer) (h : Legal k s z) :
    gap k s z D = advantageAt k s D := by
  suffices he : score (testLaw s z) D = score (SimultaneousKeys.actual k s) D from
    congrArg (· - score idealView D) he
  unfold score
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (law_eq k s z h) D)]

end

/-! ## A comparison uniform over large menus of source-dependent translations -/

section

theorem fresh_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (J : Type) [Fintype J],
        Fintype.card J ≤ 2^OppositePlant.allowance i →
        ∀ (z : Bits (dimension i) → J → HelperEntropy.Observation i)
          (D : Bits (dimension i) → ViewObserver i)
          (a : Bits (dimension i) → Bits (dimension i) → J),
          (∀ s, Mixture (StoredParity.Circuit.wires i) (D s) (P.eval i)) →
          (∀ s t, Legal i s (z s (a s t))) →
          (𝔼 s, 𝔼 t, |advantageAt i s (D s) - diff i hk s t (z s (a s t)) (D s)|) ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := stable hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh] with i hi
  intro hk J _ hc z D a hd hz
  have he := hi hk J hc z (fun s _ ↦ D s) a (fun s _ ↦ hd s)
  simp only [price,fun s t ↦ gap_eq i s _ (D s) (hz s t)] at he
  exact he

end

/-! ## The full real-versus-zero advantage and the new absolute comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "nativeAdv" => advantage (native k) N pub (fresh k)
local notation "uniformGap" D:arg =>
  |score (GSWOneCircular.zero (native k) N pub (fresh k)) D - score idealView D|

theorem original_gap (D : offer) : nativeAdv D ≤
    (𝔼 s, |advantageAt k s D|) + uniformGap D := by
  refine (NativeProtocol.original_gap k D).trans (add_le_add ?_ le_rfl)
  rw [NativeProtocol.realGap,ZeroResponse.source_eq]
  have he := Finset.abs_expect_le Finset.univ (fun s ↦ advantageAt k s D)
  simp only [advantageAt,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at he
  exact he

theorem absolute (hk : idx ≤ k) (D : offer) (Z : Ks → Ks → Obs) :
    (𝔼 s, |advantageAt k s D|) ≤
      (𝔼 s, 𝔼 t, |advantageAt k s D - diff k hk s t (Z s t) D|) +
      𝔼 s, 𝔼 t, |diff k hk s t (Z s t) D| := by
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun t _ ↦ ?_
  simpa only [sub_zero] using abs_sub_le (advantageAt k s D) (diff k hk s t (Z s t) D) 0

def Admits (hk : idx ≤ k) (D : offer) (δ : ℝ) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ 2^Cap ∧
    ∃ (z : Ks → J → Obs) (a : Ks → Ks → J),
      (∀ s t, Legal k s (z s (a s t))) ∧
      (𝔼 s, 𝔼 t, |diff k hk s t (z s (a s t)) D|) ≤ δ

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem of_bound (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hb : ∀ᶠ i in atTop, ∀ hk, Admits i hk (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,hε,hh⟩ := fresh_bound hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hε hδ) (NativeFlip.zero_to_ideal hl P D hD))
  filter_upwards [hh,hb,Mini.Remix.smaller] with i hi hg hk
  obtain ⟨J,_,hc,z,a,hz,hd⟩ := hg hk
  have he := hi hk J hc z (fun _ ↦ D i) a (fun _ ↦ hD i) hz
  exact ENNReal.ofReal_le_ofReal ((original_gap i _).trans (add_le_add
    ((absolute i hk (D i) (fun s t ↦ z s (a s t))).trans (add_le_add he hd)) le_rfl))

end

end FormalProof4FHE.LWE.GSWOneCircular.PairTranslation
