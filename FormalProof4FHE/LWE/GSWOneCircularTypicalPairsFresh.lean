import FormalProof4FHE.LWE.GSWOneCircularGameCertificatesMixtures

/-! # A restricted set of inputs for the original fresh GSW comparison -/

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

open FreshCertificates (same detail)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "O" => ViewObserver k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "Pos" => Fin (dimension k)

theorem estimate {D B : O} {m r : ℕ} {ε e : ℝ}
    (hm : m ≤ N) (hr : Room N m r (band k))
    (hd : FreshBlockMean.Bounded k D m ε) (hb : FreshBlockMean.Bounded k B m e)
    (h : MixtureOn k (same k) (detail k) r D B) :
    adv D ≤ loss k ε e (positive k χ B) (negative k χ B) := by
  obtain ⟨H,rfl⟩ := StoredDifferences.block_of_size k hm
  have hs (π : Equiv.Perm Pos) : H.card ≤ (BlockChance.block H π).card := (BlockChance.card H π).ge
  exact GameCertificates.finite k χ _ _ H _ (FreshCertificates.admits k H) hr h
    (FreshBlockMean.mixture k _ hd hs) (FreshBlockMean.mixture k _ hb hs)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem fresh_coins (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (P Q : Polynomial ℕ) (D B : ∀ i, ViewObserver i) (hD : Small D P) (hB : Small B Q)
    (he : Rare fresh B)
    (hf : ∀ᶠ i in atTop, MixtureOn i (same i) (detail i) (r i) (D i) (B i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,hε,ht⟩ := FreshBlockMean.uniform d hd hl P
  obtain ⟨e,hb,hu⟩ := FreshBlockMean.uniform d hd hl Q
  refine negligible_of_eventuallyLE ?_ (GameCertificates.small hε hb he.1 he.2)
  filter_upwards [ht,hu,BlockChance.fits hd,hr,hf] with i hi hv hm hh ho
  exact ENNReal.ofReal_le_ofReal (estimate i hm hh (hi.2 _ (hD i)) (hv.2 _ (hB i)) ho)

theorem fresh_security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (P Q : Polynomial ℕ) (D B : ∀ i, ViewObserver i) (hD : Small D P) (hB : Small B Q)
    (he : Rare fresh B)
    (hf : ∀ᶠ i in atTop, Certified i (same i) (detail i) (r i) (D i) (B i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  fresh_coins d hd hl hr P Q D B hD hB he (hf.mono fun i hi ↦ GameCertificates.mix i _ _ hi)

theorem fresh_combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
    ∀ (P Q : Polynomial ℕ) (D B : ∀ i, ViewObserver i), Small D P → Small B Q → Rare fresh B →
      (∀ᶠ i in atTop, Certified i (same i) (detail i) (BlockChance.limit i) (D i) (B i)) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,fresh_security twoWidths twoWidths_fits hl BlockChance.limit_range⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.TypicalPairs
