import FormalProof4FHE.LWE.GSWOneCircularSharedMomentPanel

/-! # The mean cost of approximating the test on genuine fresh keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)

open NativeDiagonal (energy)

open FirstParity (guess)
open IntervalMoment (average)
open NativeDiagonal (energy_rank)

/-! ## The mean cost for genuine interval keys -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "signal" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "Rows" => Finset (Fin (dimension k))
local notation "dir" A:arg => -ActiveProducts.correction k A
local notation "via" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "tests" D:arg A:arg => guess (dir A) (via D) 1
local notation "tape" => ProbComp.sampleIID (count k) (noise k)
local notation "groups" => PositiveSet.sets k
local notation "Form" => Finset (Fin (dimension k)) → PlantedMasks.Mask k → Affine.Body k → ℝ
local notation "Approx" => Finset (Fin (dimension k)) → PlantedMasks.Mask k → Affine.Body k →
  Bits (dimension k) → Bits (dimension k) → ℝ

noncomputable def table (D : offer) (A : Rows) (B : Mask) (e : Y) :=
  panel signal (tests D A) B e

noncomputable def charge (f : Form) := 𝔼 A ∈ groups, 𝔼 B, expectation tape (f A B)

theorem measured (D : offer) :
    average k D = charge k (fun A B e ↦ energy (table k D A B e) / Keys) := by
  unfold IntervalMoment.average charge
  exact Finset.expect_congr rfl fun A _ ↦ identity _ _ _

theorem le_cost (D : offer) (f : Form)
    (h : ∀ A ∈ groups, ∀ B e, energy (table k D A B e) / Keys ≤ f A B e) :
    average k D ≤ charge k f := by
  rw [measured]
  exact Finset.expect_le_expect fun A ha ↦ Finset.expect_le_expect fun B _ ↦
    monotone _ (h A ha B)

noncomputable def relative (D : offer) (A : Rows) (B : Mask) (e : Y) :=
  ((Matrix.of (table k D A B e)).rank:ℝ) / Keys

theorem by_rank (D : offer) : average k D ≤ charge k (relative k D) :=
  le_cost k D _ fun A _ B e ↦ div_le_div_of_nonneg_right
    (energy_rank _ (entry signal (tests D A) B e)) (by positivity)

def Smooth (D : offer) (δ : ℝ) :=
  ∃ G : Approx, (∀ A ∈ groups, ∀ B e s x, |G A B e s x| ≤ 1) ∧
    charge k (fun A B e ↦ work (table k D A B e) (G A B e)) ≤ δ

theorem smooth (D : offer) {δ : ℝ} (h : Smooth k D δ) : average k D ≤ δ := by
  obtain ⟨G,hg,hh⟩ := h
  exact (le_cost k D _ fun A ha B e ↦ bill _ _ (hg A ha B e)).trans hh

def Discussion (D : offer) (δ : ℝ) :=
  ∃ (G : Approx) (b : Rows → Mask → Y → ℕ),
    (∀ A ∈ groups, ∀ B e, NativeSparse.Random 1 (b A B e) (G A B e)) ∧
    charge k (fun A B e ↦ 2 * ((2:ℝ)^b A B e/Keys + error (table k D A B e) (G A B e))) ≤ δ

theorem interactive (D : offer) {δ : ℝ} (h : Discussion k D δ) : average k D ≤ δ := by
  obtain ⟨G,b,hg,hh⟩ := h
  exact (le_cost k D _ fun A ha B e ↦ protocol _ _ (hg A ha B e)).trans hh

end

/-! ## Security from rank averaged over keys and sets -/

section
local notation "regular" => OuterLWE.Secure index aux

theorem security (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, average i (D i) ≤ ε i) : DigitSlice.Secure noise D := by
  refine PositiveSet.security hl P D hd (IntervalMoment.stable D
    (negligible_of_eventuallyLE ?_ he))
  exact h.mono fun i hi ↦ ENNReal.ofReal_le_ofReal hi

theorem rank_security (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (h : negligible (fun i ↦ ENNReal.ofReal (charge i (relative i (D i))))) :
    DigitSlice.Secure noise D :=
  security hl P D hd h (Eventually.of_forall fun i ↦ by_rank i (D i))

theorem threshold (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (h : ∀ᶠ i in atTop, charge i (relative i (D i)) ≤ (1/2:ℝ)^width (index i)) :
    DigitSlice.Secure noise D :=
  security hl P D hd FreeSet.decay (h.mono fun i hi ↦ (by_rank i (D i)).trans hi)

theorem approximate (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Smooth i (D i) (ε i)) : DigitSlice.Secure noise D :=
  security hl P D hd he (h.mono fun i hi ↦ smooth i (D i) hi)

theorem protocol_security (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Discussion i (D i) (ε i)) : DigitSlice.Secure noise D :=
  security hl P D hd he (h.mono fun i hi ↦ interactive i (D i) hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedMoment
