import FormalProof4FHE.LWE.GSWOneCircularSameResponseRow

/-! # The original fresh key reduced to one mask row and no response changes -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SameResponse
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open ProjectionFibers (opposite halves)
open HelperEntropy (force)
open SimultaneousKeys (seeds generate joint actual shift)
open OppositePlant (plant planted)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open HelperEntropy (resample resample_first resample_square resample_le has_point)
open ZeroResponse (zeros projected conditional adjustment)
open HelperEntropy (resample_const)

/-! ## Reduction bounds with a common response on the two sides -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "idx" => atRoot k

local notation "aux" => NativeAux.compressedView k
local notation "Dtest" => ViewObserver k
local notation "testLaw" => NativeHints.translated k
local notation "Bound" => OppositePlant.Room k
local notation "realGame" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroGame" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "Cap" => OppositePlant.allowance k
local notation "Anchor" => (Fin (dimension k) × Bool)
local notation "p₀" => ZeroResponse.first k
local notation "flip" => negate (dimension k)
local notation "key" => choose (ZeroResponse.first k)
local notation "classOf" => tag (ZeroResponse.first k)

theorem source (hk : idx ≤ k) (hr : Bound) (hc : Fintype.card (Anchor) ≤ 2^Cap) (D : Dtest) :
    |(𝔼 s, score (joint k hk s (key s)) D) - game k true D| ≤ ZeroResponse.paid k := by
  let F := fun (s : Ks) C ↦ score (projected k hk s (shift k s (key s)) C) D
  refine (abs_sub_le _ (resample classOf
    (fun s y ↦ 𝔼 C, F s (plant k s (flip y) C))) _).trans (add_le_add ?_ ?_)
  · simp_rw [SimultaneousKeys.joint,ZeroResponse.average]
    rw [abs_sub_comm]
    exact FiberPlant.hide k hr hc classOf id flip F fun _ _ ↦ ZeroResponse.unit k _ D
  unfold game ZeroResponse.conditional
  apply bound
  intro s y he C
  exact ZeroResponse.refresh k hk s (flip y) _ _ (planted k s (flip y) C)
    (SimultaneousKeys.target k s (flip y) (key s) (opposite p₀ s y he)) D

theorem baseline (hk : idx ≤ k) (hr : Bound) (hc : Fintype.card (Anchor) ≤ 2^Cap) (D : Dtest) :
    |(𝔼 t, score (aux hk t 0) D) - game k false D| ≤ ZeroResponse.paid k := by
  let F := fun (t : Ks) C ↦ score (projected k hk t 0 C) D
  refine (abs_sub_le _ (resample classOf
    (fun s y ↦ 𝔼 C, F (flip y) (plant k s (flip y) C))) _).trans (add_le_add ?_ ?_)
  · simp_rw [ZeroResponse.average]
    rw [abs_sub_comm]
    exact FiberPlant.reverse k hr hc classOf flip F fun _ _ ↦ ZeroResponse.unit k _ D
  unfold game ZeroResponse.conditional
  apply bound
  intro s y _ C
  exact ZeroResponse.refresh k hk (flip y) (flip y) 0 _ rfl (by simp) D

theorem comparison (hk : idx ≤ k) (hr : Bound) (hc : Fintype.card (Anchor) ≤ 2^Cap)
    (D : Dtest) {ε : ℝ}
    (ha : (𝔼 s, |score (actual k s) D - score (joint k hk s (key s)) D|) ≤ ε)
    (hb : (𝔼 t, |score (testLaw t 0) D - score (aux hk t 0) D|) ≤ ε) :
    |advantage g N pub (fresh k) D - gap k D| ≤
      (ε + ZeroResponse.paid k) + (ε + ZeroResponse.paid k) := by
  change |(|score realGame D - score zeroGame D|) - gap k D| ≤ _
  rw [gap,ZeroResponse.source_eq,ZeroResponse.zero_eq]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add ?_ (source k hk hr hc D)))
    ((abs_sub_le _ _ _).trans (add_le_add ?_ (baseline k hk hr hc D))))
  · rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans ha
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans hb

end

/-! ## Full equivalence with a single changed mask row and unchanged responses -/

section

variable (k : ℕ)

theorem reduction (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        |advantage (native i) (dimension i) (publicSamples i) (fresh i) D - gap i D| ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := NativeAux.transfer hl P
  have ht := negligible_ofReal_add hε ZeroResponse.paid_small
  refine ⟨_,negligible_ofReal_add ht ht,?_⟩
  filter_upwards [hh,Mini.Remix.smaller,OppositePlant.room,fits] with i hi hk hr hc
  intro D hD
  refine comparison i hk hr hc D (ε := ε i) ?_ (hi hk (fun _ ↦ 0) (fun _ ↦ D) (fun _ ↦ hD))
  simp_rw [fun s ↦ SimultaneousKeys.actual_score i s (choose (ZeroResponse.first i) s) D]
  exact hi hk (fun s ↦ shift i s (choose (ZeroResponse.first i) s)) (fun _ ↦ D) (fun _ ↦ hD)

def Secure : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal (gap i (D i)))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure := by
  constructor
  · intro hc P D hD
    obtain ⟨ε,hε,hh⟩ := reduction hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (hc P D hD))
    filter_upwards [hh] with i hi
    have hx := hi (D i) (hD i)
    rw [abs_sub_comm] at hx
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp hx).2)
  intro hs P D hD
  obtain ⟨ε,hε,hh⟩ := reduction hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (hs P D hD))
  filter_upwards [hh] with i hi
  exact ENNReal.ofReal_le_ofReal
    (sub_le_iff_le_add.mp (abs_le.mp (hi (D i) (hD i))).2)

end

end FormalProof4FHE.LWE.GSWOneCircular.SameResponse
