import FormalProof4FHE.LWE.GSWOneCircularFreshCertificatesView

/-! # Pointwise fractional certificates for the original fresh GSW key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open PairCertificates (Admits event tail)

open NativeHints (expose address address_pair reference baseLevel relevant)
open FreshBlockMean (shift move)
open BlockChance (block)
open PrecisionGates (twoWidths twoWidths_fits)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "O" => ViewObserver k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

theorem estimate {r m : ℕ} {δ ε : ℝ} {D : O} (hd : Mixed k r δ D)
    (hm : m ≤ N) (hr : Room N m r (band k)) (he : FreshBlockMean.Bounded k D m ε) :
    adv D ≤ (2^rounds k-1)*ε + (2^rounds k*δ + tail k) := by
  obtain ⟨H,rfl⟩ := StoredDifferences.block_of_size k hm
  have hs := FreshBlockMean.mixture k (block H) he (fun π ↦ (BlockChance.card H π).ge)
  exact StoredDifferences.finite k χ _ _ H _ (admits k H) hr hd hs

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem coins (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hf : ∀ᶠ i in atTop, Mixed i (r i) (δ i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,he,ht⟩ := FreshBlockMean.uniform d hd hl P
  refine negligible_of_eventuallyLE ?_ (StoredDifferences.negligible_bound he hδ)
  filter_upwards [ht,BlockChance.fits hd,hr,hf] with i hi hm hu ho
  exact ENNReal.ofReal_le_ofReal (estimate i ho hm hu (hi.2 _ (hD i)))

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hf : ∀ᶠ i in atTop, Certified i (r i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine coins d hd hl hr P D hD (δ := fun _ ↦ 0) ?_ ?_
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact hf.mono fun i hi ↦ StoredDifferences.mixed i (same i) (detail i) hi

theorem reads (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hf : ∀ᶠ i in atTop, ReadsAll i (r i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  security d hd hl hr P D hD (hf.mono fun i hi ↦ certified i hi)

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
        (∀ᶠ i in atTop, Certified i (BlockChance.limit i) (D i)) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl BlockChance.limit_range⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshCertificates
