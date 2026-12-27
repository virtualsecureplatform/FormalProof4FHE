import FormalProof4FHE.LWE.GSWOneCircularZeroLeavesSupport

/-! # Binary LWE with adaptive certificates only on acceptance -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ZeroLeaves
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
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)

/-! ## A uniform price for families supported on adaptive subcubes -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Family" => Bits (dimension k) → ViewObserver k

open ShiftReports (vote)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

def Price (p : ℕ) (ε : ℝ) :=
  ∀ (D : Family) (Z : Move), (∀ s, Mixture S (D s) p) →
    (∀ X, Supported (reserve k) (fun s ↦ vote (D s) (save (X + Z s)))) →
      (𝔼 s, |run (fresh k) s (Z s) (rawTest (D s)) - score idealView (D s)|) ≤ ε

theorem to_pay (D : offer) (s : Ks) (Z : Obs) :
    score (NativeHints.translated k s Z) D =
      run (fresh k) s Z (rawTest D) := by
  simp only [run,score,NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind]
  rfl

theorem price (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧ Price i (P.eval i) (ε i) := by
  obtain ⟨ε,hε,h⟩ := NativeHybrid.family_bound hl (queryPoly P)
  refine ⟨fun i ↦ max 0 (ε i + (1/2:ℝ)^i),?_,?_⟩
  · simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_le,max_eq_right]
    exact negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible
  filter_upwards [h] with i hi
  refine ⟨le_max_left _ _,?_⟩
  intro D Z hd hx
  let F := fun s ↦ shifted i (D s) (Z s)
  have hs : ∀ s, Mixture (StoredParity.Circuit.wires i) (F s) ((queryPoly P).eval i) :=
    fun s ↦ shifted_gates i P _ (hd s) _
  have ht (X) : Supported (reserve i) (NativeBias.pay i F X) := by
    have hp : NativeBias.pay i F X = fun s ↦ vote (D s)
        (storeTranscript (native i) (n := dimension i) (p := publicSamples i) (X + Z s)) := by
      funext s
      simp only [NativeBias.pay,F,NativeShift.shifted,unpack,readView_storeTranscript,vote]
    rw [hp]
    exact hx X
  have hh := hi _ (NativeMoment.valid i).2.1 F hs _ (accurate i _ ht) (blank i)
  simp only [NativeProtocol.gap,NativeProtocol.difference,F,NativeShift.shift_blank,
    shift_ideal,to_pay] at hh
  exact hh.trans (le_max_right _ _)

end

/-! ## Certificates on accepting completions of a translated key -/

section

open Operational (Reusable)

/-- Only accepting completions require certificates, for each fixed
translated batch. There is no bound on the number of certificates. -/
theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hm : ∀ᶠ i in atTop, ∃ Z, NativeShift.Correct i Z ∧
      ∀ X, Supported (reserve i) (NativeShift.table i (D i) Z X)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine ⟨Operational.native_correct,NativeShift.secure hl P D hd _
    DiscreteGaussianTail.half_pow_negligible ?_⟩
  filter_upwards [hm] with i hi
  obtain ⟨Z,hz,hX⟩ := hi
  exact ⟨Z,hz,_,(NativeMoment.valid i).2.1,accurate i _ hX⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ZeroLeaves
