import FormalProof4FHE.LWE.GSWOneCircularStoredDifferencesMasks

/-! # Signed sums on the stored fresh key with all masks available -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredDifferences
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

open PairCertificates (Fractional Reads Admits event tail)
open RareShift (step)

open FreshBlockMean (move)
open BlockChance (block)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "out" => PairBalance.test k

def Approx (r : ℕ) (B δ : ℝ) (D : O) :=
  ∃ b e : Mask → ℝ, (𝔼 A, b A) ≤ B ∧ (𝔼 A, e A) ≤ δ ∧
    ∀ A, BlockChance.Near k r (b A) (e A) (fun v ↦ out D (A,v))

def Exact (r : ℕ) (B : ℝ) (D : O) :=
  ∀ A, BlockChance.Budget k r B (fun v ↦ out D (A,v))

theorem of_exact {r : ℕ} {B : ℝ} {D : O} (hd : Exact k r B D) :
    Approx k r B 0 D :=
  ⟨fun _ ↦ B,fun _ ↦ 0,by simp,by simp,fun A ↦ ⟨_,hd A,by simp⟩⟩

theorem control {r : ℕ} {B δ : ℝ} {D : O} (hd : Approx k r B δ D)
    (H : SetK) (hr : Room N H.card r (band k)) :
    Controlled k (move k (block H))
      (2^rounds k * δ + (2/(band k:ℝ))^rounds k * B) D := by
  obtain ⟨b,e,hb,he,h⟩ := hd
  refine ⟨fun A ↦ 2^rounds k*e A + (2/(band k:ℝ))^rounds k*b A,?_,?_⟩
  · simp only [Finset.expect_add_distrib,← Finset.mul_expect]
    gcongr
  intro A
  obtain ⟨G,hg,ha⟩ := h A
  have hc := BlockChance.rare k hg H hr
  have hl : 0 < band k := by unfold band; positivity
  refine LocalChanges.perturb _ ?_ ha
  exact RareShift.bound _ (RareShift.repeated _ hl hc (rounds k))

theorem block_of_size {m : ℕ} (hm : m ≤ N) : ∃ H : SetK, H.card = m := by
  obtain ⟨H,_,hh⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : SetK).card by simpa using hm)
  exact ⟨H,hh⟩

theorem compare {r m : ℕ} {B δ ε : ℝ} {D : O} (hd : Approx k r B δ D)
    (hm : m ≤ N) (hr : Room N m r (band k)) (he : FreshBlockMean.Bounded k D m ε) :
    adv D ≤ FreshBlockMean.loss k B δ ε := by
  obtain ⟨H,rfl⟩ := block_of_size k hm
  have hc := control k hd H hr
  have hs := FreshBlockMean.mixture k (block H) he (fun π ↦ (BlockChance.card H π).ge)
  rw [FreshBlockMean.loss,add_assoc]
  exact estimate k χ _ hc hs

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Fits (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (r : ℕ → ℕ) (B : Polynomial ℕ) (δ : ℕ → ℝ), BlockChance.Range d r ∧
    negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, Approx i (r i) ↑(B.eval i) (δ i) (D i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (hf : Fits d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨r,B,δ,hr,hδ,hf⟩ := hf
  obtain ⟨ε,hε,ht⟩ := FreshBlockMean.uniform d hd hl P
  refine negligible_of_eventuallyLE ?_ (FreshBlockMean.decay B hε hδ)
  filter_upwards [ht,BlockChance.fits hd,hr,hf] with i hi hm hu ho
  exact ENNReal.ofReal_le_ofReal (compare i ho hm hu (hi.2 _ (hD i)))

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredDifferences
