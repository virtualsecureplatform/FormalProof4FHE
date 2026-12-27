import FormalProof4FHE.LWE.GSWOneCircularPairAccessCounts

/-! # Charging response records in the original fresh GSW game -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairAccess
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

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open FieldBlocks (Design allowance)
open FreshBlockMean (shift move)
open PairCertificates (Admits Reads)
open FieldBlocks (edges)
open PairPacking (Packing)
open SummaryPairs (reaction)

open PackedBlocks (free away chunk Determines Randomized)
open FreshBlockMean (coeff)

open StableChanges (Records fee)

open IntervalCover.Circuit.Gates.Decode (unpack)
open StableKey (Covered Extends)

open BlockChance (block touched)
open PairCertificates (marginal)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "Pos" => Fin (dimension k)
local notation "out" => PairBalance.test k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "Edge" => Fin (dimension k) × Fin (dimension k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable {I : Type} [Fintype I] [Nonempty I] (H : I → Finset (Fin (dimension k)))

variable (D : ViewObserver k)

def Path (C : Finset Edge → Prop) (f : Y → ℝ) :=
  ∃ U : Y → Finset Edge, ∀ v, f v ≠ 0 → C (U v) ∧ ∀ w, same k v w →
    PairPaths.Same k (U v) w v → U w = U v ∧ f w = f v

def Reads (C : Finset Edge → Prop) := ∀ A : Mask, Path k C (fun v ↦ out D (A,v))

theorem path {C C' : Finset Edge → Prop} {f : Y → ℝ} (h : ∀ V, C V → C' V)
    (hf : Path k C f) : Path k C' f := by
  obtain ⟨U,hu⟩ := hf
  exact ⟨U,fun v hv ↦ ⟨h _ (hu v hv).1,(hu v hv).2⟩⟩

theorem hit (U : Finset Edge) :
    StableChanges.hit (PairCertificates.event T Table) U = touched T U Table := by
  ext j
  simp [StableChanges.hit,PairCertificates.event,touched]

theorem priced {q : ℝ} {f : Y → ℝ} (h : Path k (fun V ↦ Affordable N T.card V q) f) :
    ∃ U : Y → Finset Edge, Records (same k) (detail k) f U ∧
      ∀ v, f v ≠ 0 → RareShift.chance (StableChanges.hit (PairCertificates.event T Table) (U v)) ≤ q := by
  obtain ⟨U,hu⟩ := h
  refine ⟨U,fun v hv w hw ha ↦ (hu v hv).2 w hw (FreshCertificates.full k hw ha),?_⟩
  intro v hv
  rw [hit]
  exact prob T (U v) Table (hu v hv).1 (BlockChance.large k)

theorem uses {m : ℕ} (hm : m ≤ N) {q : ℝ} (hq : 0 ≤ q)
    (h : Reads k D (fun V ↦ Affordable N m V q)) : StoredAccess.Uses k m D q 1 0 := by
  obtain ⟨S,rfl⟩ := StoredDifferences.block_of_size k hm
  refine ⟨Equiv.Perm Pos,inferInstance,inferInstance,block S,
    fun j ↦ (BlockChance.card S j).ge,?_⟩
  exact StoredAccess.access k _ D hq (FreshCertificates.admits k S) fun A ↦ priced k S (h A)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {q : ℝ} (hq : 0 ≤ q) (hu : q < 1/2)
    (hf : ∀ᶠ i in atTop, Reads i (D i) (fun V ↦ Affordable (dimension i) (d (atRoot i)) V q)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine StoredAccess.exact_security d hd hl P D hD hu ?_
  filter_upwards [hf,BlockChance.fits hd] with i hi hm
  exact uses i (D i) hm hq hi

def Range (r u : ℕ → ℕ) := ∀ᶠ i in atTop,
  u i * ((twoWidths (atRoot i):ℝ)/dimension i) +
    r i * marginal (dimension i) (twoWidths (atRoot i)) ≤ 1/3

theorem mixed (hl : Hard twoWidths)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {r u : ℕ → ℕ} (hc : Range r u)
    (hf : ∀ᶠ i in atTop, Reads i (D i) (fun V ↦ Within V (r i) (u i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine security twoWidths twoWidths_fits hl P D hD
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) ?_
  filter_upwards [hc,hf] with i hi h
  exact fun A ↦ path i (fun _ hv ↦ pay hv hi) (h A)

theorem pair_range : Range pairCount (fun _ ↦ 0) := by
  filter_upwards [eventually_ge_atTop 9] with i hi
  simpa using pair_price hi

theorem row_range : Range (fun _ ↦ 0) rowCount := by
  filter_upwards [eventually_ge_atTop 9] with i hi
  simpa using row_price hi

theorem both : Range (fun i ↦ pairCount i / 2) (fun i ↦ rowCount i / 2) :=
  (eventually_ge_atTop 9).mono fun _ hi ↦ together hi

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
        ∀ r u : ℕ → ℕ, Range r u →
        (∀ᶠ i in atTop, Reads i (D i) (fun V ↦ Within V (r i) (u i))) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,fun P D hD _ _ ↦ mixed hl P D hD⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairAccess
