import FormalProof4FHE.LWE.GSWOneCircularTypicalPairsFresh

/-! # A restricted set of inputs for the reusable interval GSW comparison -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.TypicalPairs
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

open IntervalBits (band)
open BlockChance (Room)

open GameCertificates (Rare loss positive negative MixtureOn Certified)
open PrecisionGates (twoWidths twoWidths_fits)
open LocalLevels (Valid)
open IntervalCover (noise)

open IntervalCertificates (Amount same detail)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "O" => ViewObserver k
local notation "χ" => noise k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

theorem interval_bound {D B : O} {j a r : ℕ} {ε e : ℝ}
    (hm : dimension j ≤ N) (hr : Room N (dimension j) r (band k))
    (hd : BlockMean.SmallMeans k a (BlockMean.profile k D) ε j)
    (hb : BlockMean.SmallMeans k a (BlockMean.profile k B) e j)
    (h : MixtureOn k (same k a) (detail k) r D B) :
    adv D ≤ loss k ε e (positive k χ B) (negative k χ B) := by
  obtain ⟨H,hH⟩ := StoredDifferences.block_of_size k hm
  rw [← hH] at hr
  exact GameCertificates.finite k χ _ _ H _ (IntervalCertificates.admits k a H) hr h
    (IntervalCertificates.mean k H hd hH) (IntervalCertificates.mean k H hb hH)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem interval_coins {j a r : ℕ → ℕ} (h : Valid j a) (hr : Amount j r)
    (P Q : Polynomial ℕ) (D B : ∀ i, ViewObserver i) (hD : Small D P) (hB : Small B Q)
    (he : Rare noise B)
    (hf : ∀ᶠ i in atTop, MixtureOn i (same i (a i)) (detail i) (r i) (D i) (B i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,hε,ht⟩ := BlockMean.uniform h.paid P
  obtain ⟨e,hb,hu⟩ := BlockMean.uniform h.paid Q
  refine negligible_of_eventuallyLE ?_ (GameCertificates.small hε hb he.1 he.2)
  filter_upwards [ht,hu,h.fits,hr,hf] with i hi hv hm hh ho
  have hsm : dimension (j i) ≤ dimension i := by
    rw [Correction.Worst.Padding.dim_formula,Correction.Worst.Padding.dim_formula]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _)
  exact ENNReal.ofReal_le_ofReal (interval_bound i hsm hh (hi.2 _ (hD i)) (hv.2 _ (hB i)) ho)

theorem interval_security {j a r : ℕ → ℕ} (h : Valid j a) (hr : Amount j r)
    (P Q : Polynomial ℕ) (D B : ∀ i, ViewObserver i) (hD : Small D P) (hB : Small B Q)
    (he : Rare noise B)
    (hf : ∀ᶠ i in atTop, Certified i (same i (a i)) (detail i) (r i) (D i) (B i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  interval_coins h hr P Q D B hD hB he (hf.mono fun i hi ↦ GameCertificates.mix i _ _ hi)

theorem interval_combined (hl : Hard dimension) :
    Operational.Reusable noise ∧ Operational.Through noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ r : ℕ → ℕ, PairMass.Range r →
        ∀ (P Q : Polynomial ℕ) (D B : ∀ i, ViewObserver i), Small D P → Small B Q → Rare noise B →
          (∀ᶠ i in atTop, Certified i (same i (a i)) (detail i) (r i) (D i) (B i)) →
            negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg,j,a,hm,ht,h,_⟩ := BlockMean.combined hl
  exact ⟨hc,hg,j,a,hm,ht,h,fun _ hr ↦ interval_security h (IntervalCertificates.amount h hr)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.TypicalPairs
