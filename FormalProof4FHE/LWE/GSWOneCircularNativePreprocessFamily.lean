import FormalProof4FHE.LWE.GSWOneCircularNativePreprocessRate

/-! # Fresh GSW security for preprocessed systems of binary equations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
open Prediction BooleanRestriction Filter
open scoped FormalProof4FHE ENNReal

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
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)
local notation "q" => modulus k
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Hfee" => (1/2:ℝ)^k
local notation "Tfee" => HelperEntropy.charge k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeParity (Slice Control selectRow conditional advantage_le control_of_offset)
open HelperEntropy (displacement)

local notation "view" => StoredParity.Circuit.View k
open NativeWord (Feature Systems Informed words)

def Tests (d a m l : ℕ) (D : offer) :=
  ∀ j, Control k j → ∃ (p : ℕ) (θ : view → Bits p) (φ : Bits p → Bits l) (J : Bits l → ℝ),
    (∀ i, Feature k j (fun Y ↦ θ Y i)) ∧ (∀ i, Formula m d (fun x ↦ φ x i)) ∧
    Systems a W J ∧ ∀ Y, Sketch.accept (D Y) = J (φ (θ Y))

theorem local_test {d a m l : ℕ} {D : ViewObserver k} (ht : Tests k d a m l D)
    (j : Col) (hj : Control k j) (e : Fin (words k) ↪ Fin N) :
    Local m d l a W j e (rawTest D) := by
  obtain ⟨p,θ,φ,J,hθ,hφ,hJ,h⟩ := ht j hj
  intro Y hy
  have hw : Wiring (fun x ↦ θ (save (Y x))) := fun i ↦ NativeWord.literal k hy _ (hθ i)
  refine ⟨fun x ↦ φ (θ (save (Y x))),J,fun i ↦ Formula.pull hw (hφ i),hJ,?_⟩
  exact funext fun x ↦ h (save (Y x))

noncomputable def error (d a m l : ℕ) :=
  (M:ℝ) * (2 * (Tfee + columnError d a m l k)) + Hfee

theorem finite (hk : 1 ≤ k) {d a m l : ℕ}
    (hs : Space (words k) ((k+1)^4) ((k+1)^3) (length d k) d a W (orderAt d a k) W k)
    (hb : NativeWord.Fits k (a * orderAt d a k))
    (D : Informed k) (hd : ∀ s, Tests k d a m l (D s)) :
    conditional k D ≤ error k d a m l := by
  refine NativeWord.many_of_accurate R t (show 0 ≤ columnError d a m l k from budget_nonneg)
    (NativeWord.shift_bound k hb) (NativeWord.enough k hk) mark (fun s ↦ rawTest (D s)) ?_
  intro s h j hj
  obtain ⟨e,he⟩ := NativeWord.select s h
  exact ⟨e,he,accurate (show q = 2^W by unfold modulus; rfl) hs _ s j e _
    (local_test k (hd s) j (control_of_offset k s j hj) e)⟩

theorem error_small (d a : ℕ) (P L : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (error i d a (P.eval i) (L.eval i))) := by
  have hh := negligible_ofReal_add HelperEntropy.charge_small (column_error_small d a P L)
  have hg := scaled rowPolynomial (negligible_ofReal_add hh hh)
  simpa only [error,rowPolynomial_eval,← two_mul] using
    negligible_ofReal_add hg DiscreteGaussianTail.half_pow_negligible

theorem conditional_secure (D : ∀ i, Informed i) (d a : ℕ) (P L : Polynomial ℕ)
    (hd : ∀ᶠ i in atTop, ∀ s, Tests i d a (P.eval i) (L.eval i) (D i s)) :
    negligible (fun i ↦ ENNReal.ofReal (conditional i (D i))) := by
  refine negligible_of_eventuallyLE ?_ (error_small d a P L)
  filter_upwards [hd,ready d a,eventually_ge_atTop 1] with i hi hr hk
  exact ENNReal.ofReal_le_ofReal (finite i hk hr.1 hr.2 _ hi)

theorem original (D : ∀ i, ViewObserver i) (d a : ℕ) (P L : Polynomial ℕ)
    (hd : ∀ᶠ i in atTop, Tests i d a (P.eval i) (L.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeParity.advantage_le i (D i)))
    (conditional_secure _ d a P L ?_)
  exact hd.mono fun _ hi _ ↦ hi

/-- A polynomial number of bounded-depth Boolean preprocessing
outputs can feed a randomized adaptive tree of systems of polynomial
equations. The formulas have a polynomial fan-in cap. -/
theorem stored (D : ∀ i, ViewObserver i) (d a : ℕ) (P L : Polynomial ℕ)
    (hd : ∀ᶠ i in atTop, ∃ (p : ℕ) (θ : StoredParity.Circuit.View i → Bits p)
      (φ : Bits p → Bits (L.eval i)) (J : Bits (L.eval i) → ℝ),
      (∀ j, (fun Y ↦ θ Y j) ∈ StoredParity.Circuit.wires i) ∧
      (∀ j, Formula (P.eval i) d (fun x ↦ φ x j)) ∧ Systems a (width i) J ∧
      ∀ Y, Sketch.accept (D i Y) = J (φ (θ Y))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original D d a P L
  filter_upwards [hd] with i hi
  obtain ⟨p,θ,φ,J,hθ,hφ,hJ,h⟩ := hi
  exact fun j _ ↦ ⟨p,θ,φ,J,fun z ↦ NativeWord.wire i j _ (hθ z),hφ,hJ,h⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativePreprocess
