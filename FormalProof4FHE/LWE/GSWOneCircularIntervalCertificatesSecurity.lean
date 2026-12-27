import FormalProof4FHE.LWE.GSWOneCircularIntervalCertificatesBlocks

/-! # Pointwise fractional certificates for the reusable interval family -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCertificates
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
open RareShift (step)

open BlockMean (Coins lift)
open BlockChance (block)
open LocalLevels (Agrees Valid)
open IntervalCover (noise)

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

def Amount (j r : ℕ → ℕ) :=
  ∀ᶠ k in atTop, Room (dimension k) (dimension (j k)) (r k) (band k)

theorem amount {j a r : ℕ → ℕ} (h : Valid j a) (hr : PairMass.Range r) : Amount j r := by
  filter_upwards [PairPacking.room h (PairMass.smaller hr)] with i hi
  refine BlockChance.enough (BlockChance.large i) ?_
  let m := dimension (j i)
  have hm : 2 ≤ m := BlockChance.large _
  have hs : r i ≤ PairMass.side (r i)^2 :=
    (Nat.le_succ _).trans (PairMass.side_lower _)
  have hh : band i ≤ (band i)^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (m+1)^2 * (band i)^2 * PairMass.side (r i)^2 * m^2 := by
      have ht : 4 ≤ (m+1)^2 := by nlinarith
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul ht hh) hs)
    _ = (m * (band i * PairMass.side (r i) * (m+1)))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hi _

theorem coins {j a r : ℕ → ℕ} (h : Valid j a) (hr : Amount j r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hf : ∀ᶠ i in atTop, Mixed i (a i) (r i) (δ i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,he,ht⟩ := BlockMean.uniform h.paid P
  refine negligible_of_eventuallyLE ?_ (StoredDifferences.negligible_bound he hδ)
  filter_upwards [ht,h.fits,hr,hf] with i hi hm hu ho
  have hsm : dimension (j i) ≤ dimension i := by
    rw [Correction.Worst.Padding.dim_formula,Correction.Worst.Padding.dim_formula]
    gcongr
  exact ENNReal.ofReal_le_ofReal (estimate i ho hsm hu (hi.2 _ (hD i)))

theorem security {j a r : ℕ → ℕ} (h : Valid j a) (hr : Amount j r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hf : ∀ᶠ i in atTop, Certified i (a i) (r i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine coins h hr P D hD (δ := fun _ ↦ 0) ?_ ?_
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact hf.mono fun i hi ↦ StoredDifferences.mixed i (same i (a i)) (detail i) hi

theorem reads {j a r : ℕ → ℕ} (h : Valid j a) (hr : PairMass.Range r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hf : ∀ᶠ i in atTop, Determines i (a i) (r i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  security h (amount h hr) P D hD
    (hf.mono fun i hi ↦ StoredDifferences.certified i (same i (a i)) (detail i) hi)

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ r : ℕ → ℕ, PairMass.Range r →
        ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
          (∀ᶠ i in atTop, Certified i (a i) (r i) (D i)) →
            negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg,j,a,hm,ht,h,_⟩ := BlockMean.combined hl
  exact ⟨hc,hg,j,a,hm,ht,h,fun _ hr ↦ security h (amount h hr)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCertificates
