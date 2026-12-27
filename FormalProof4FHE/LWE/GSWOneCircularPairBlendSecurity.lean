import FormalProof4FHE.LWE.GSWOneCircularPairBlendEstimate

/-! # Full fresh security from signed tests and averaged shifts -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairBlend
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open PlantedMasks (delta)

open PairTranslation (Legal advantageAt)
open PairRank (table)

/-! ## A polynomial loss in the signed comparison -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

abbrev Target := ∀ i : ℕ, Bits (dimension i) → Bits (dimension i) → ℝ

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (g : Target)
    (ha : ∀ᶠ i in atTop, ∀ hk, Admits i hk (P.eval i) (g i)) :
    negligible (fun i ↦ ENNReal.ofReal (size i (g i))) := by
  obtain ⟨ε,hε,hh⟩ := stable hl P
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hh,ha,Mini.Remix.smaller,OppositePlant.room] with i hi hg hk hr
  obtain ⟨_,_,w,G,T,hw,ht,hc,he⟩ := hg hk
  rw [← he]
  exact ENNReal.ofReal_le_ofReal (finite i hk hr (hi hk) w G T hw ht hc)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem original (hl : Hard dimension) (P Q L : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P) (g : Target)
    (ha : ∀ᶠ i in atTop, ∀ hk, Admits i hk (Q.eval i) (g i))
    (hb : ∀ᶠ i in atTop, (𝔼 s, |advantageAt i s (D i)|) ≤ ((L.eval i : ℕ) : ℝ) * size i (g i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (scaled L (secure hl Q g ha)) (NativeFlip.zero_to_ideal hl P D hD))
  filter_upwards [hb] with i hi
  exact ENNReal.ofReal_le_ofReal ((PairTranslation.original_gap i (D i)).trans
    (add_le_add hi le_rfl))

end

/-! ## Averaging arbitrary source-preserving translations -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "idx" => atRoot k

variable {U : Type} [Fintype U]

noncomputable def shifted (D : offer) (z : Ks → Obs) (s : Ks) :=
  PairTranslation.read k (z s) D

theorem ordinary {m : ℕ} (D : offer) (hd : Mixture S D m) (z : Ks → Obs)
    (h : ∀ s, Legal k s (z s)) :
    Available k m (fun s _ ↦ advantageAt k s D) (fun _ ↦ shifted k D z) := by
  refine ⟨Unit,inferInstance,by simp; exact Nat.one_le_two_pow,
    fun s _ ↦ z s,fun _ _ ↦ D,fun _ _ ↦ (),fun _ _ ↦ hd,?_,rfl⟩
  funext s t
  exact (PairTranslation.gap_eq k s (z s) D (h s)).symm

theorem from_shifts (hk : idx ≤ k) {m : ℕ} (D : offer) (hd : Mixture S D m)
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (z : U → Ks → Obs) (hz : ∀ u s, Legal k s (z u s))
    (hr : ∀ t, PairRank.cost k hk t (blend k w (fun u ↦ shifted k D (z u))) ≤ 2^Cap) :
    Admits k hk m (fun s _ ↦ advantageAt k s D) := by
  refine ⟨U,inferInstance,w,fun _ s _ ↦ advantageAt k s D,fun u _ ↦ shifted k D (z u),?_,
    fun u ↦ ordinary k D hd (z u) (hz u),hr,?_⟩
  · simpa only [fun u ↦ abs_of_nonneg (hw u)] using hs
  funext s t
  simp only [total,← Finset.sum_mul,hs,one_mul]

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem source (hl : Hard dimension) (P Q : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (ha : ∀ᶠ i in atTop, ∀ hk,
      Admits i hk (Q.eval i) (fun s _ ↦ advantageAt i s (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P Q 1 D hD (fun i s _ ↦ advantageAt i s (D i)) ha
  exact Eventually.of_forall fun i ↦ by
    simp only [size,Finset.expect_const Finset.univ_nonempty,Polynomial.eval_one,
      Nat.cast_one,one_mul,le_refl]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairBlend
