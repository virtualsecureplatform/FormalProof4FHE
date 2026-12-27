import FormalProof4FHE.LWE.GSWOneCircularPairPathsRecords

/-! # Adaptive pair reads after all masks and relative responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairPaths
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
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

open BlockMean (Coins profile)
open PairPacking (Supported Packing)

open BlockSweep (Approximates Expansion sweep)
open PairPacking (Name)

open PairPacking (Meets)

open BlockMean (average)

open SweepComparison (Rates)
open scoped Topology

open PairMass (Close)

open BlockMean (lift_add lift_zero)

/-! ## Adaptive reads after seeing the relative responses and all masks -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k

local notation "Pos" => Fin (dimension k)
local notation "W" => width k
local notation "out" => PairBalance.test k

local notation "Rel" => Finset (Pos × Pos)
variable {a r : ℕ}

variable {H : Finset (Fin (dimension k))}
local notation "full" => (Finset.univ : Finset (Fin (dimension k)))

def Tracks (a r : ℕ) (F : Y → ℝ) : Prop :=
  ∃ R : Y → Rel, ∀ v, F v ≠ 0 → (R v).card ≤ r ∧
    ∀ w, LocalLevels.Agrees k full a w v → Same k (R v) w v →
      R w = R v ∧ F w = F v

noncomputable def trim (r : ℕ) (V : Rel) : Report k r :=
  if h : V.card ≤ r then ⟨V,h⟩ else ⟨∅,by simp⟩

theorem tracks {F : Y → ℝ} (hf : Tracks k a r F) :
    ∃ R : Y → Report k r, Stable k a F R := by
  obtain ⟨R,hR⟩ := hf
  refine ⟨fun v ↦ trim k r (R v),?_⟩
  intro v hv S hs u
  obtain ⟨hc,he⟩ := hR v hv
  have ht : (trim k r (R v)).val = R v := by simp [trim,hc]
  change ∀ p ∈ (trim k r (R v)).val, ¬Meets S p at hs
  rw [ht] at hs
  obtain ⟨h₁,h₂⟩ := he _ (free k a u v) (same k a u v hs)
  exact ⟨congrArg (trim k r) h₁,h₂⟩

def Reads (a r : ℕ) (D : O) :=
  ∀ A : Mask, Tracks k a r (fun v ↦ out D (A,v))

theorem exact {D : O} (hd : Reads k a r D) : PairView.Exact k a r 1 D := by
  intro A
  obtain ⟨R,hr⟩ := tracks k (hd A)
  exact budget k hr (fun v ↦ DigitSlice.unit k D (A,v))

/-- A sufficient condition using only actual bits and adaptive pair reads. -/
def RawReads (a r : ℕ) (D : O) :=
  ∀ A : Mask, ∃ R : Y → Rel, ∀ v, out D (A,v) ≠ 0 → (R v).card ≤ r ∧
    ∀ w : Y, (∀ c (t : Fin W), (c,t) ∉ LocalLevels.omitted k full a →
      bitAt k (w c) t.val = bitAt k (v c) t.val) → Same k (R v) w v →
        R w = R v ∧ out D (A,w) = out D (A,v)

theorem raw {D : O} (hd : RawReads k a r D) : Reads k a r D := by
  intro A
  obtain ⟨R,hR⟩ := hd A
  exact ⟨R,fun v hv ↦ ⟨(hR v hv).1,fun w he ↦ (hR v hv).2 w (LocalLevels.bit_eq k he)⟩⟩

end

/-! ## Private reader coins and exceptional masks -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k

local notation "out" => PairBalance.test k

variable {a r : ℕ}

variable {H : Finset (Fin (dimension k))}

noncomputable def failure (a r : ℕ) (F : Y → ℝ) : ℝ :=
  if Tracks k a r F then 0 else 1

theorem price (a r : ℕ) {F : Y → ℝ} (hu : ∀ b, |F b| ≤ 1) :
    Close k a r 1 (failure k a r F) F := by
  by_cases ht : Tracks k a r F
  · obtain ⟨R,hR⟩ := tracks k ht
    exact ⟨F,budget k hR hu,by simp [failure,ht]⟩
  have hz : Stable k a (fun _ ↦ 0) (fun _ ↦ trim k r ∅) := by
    intro b hb
    exact (hb rfl).elim
  refine ⟨_,budget k hz (by simp),?_⟩
  simpa [failure,ht] using hu

def Mixed (a r : ℕ) (δ : ℝ) (D : O) :=
  ∃ e : Mask → ℝ, (𝔼 A, e A) ≤ δ ∧
    ∀ A, ∃ (J : Type) (_ : Fintype J) (μ : ProbComp J) (F : J → Y → ℝ),
      (∀ j v, |F j v| ≤ 1) ∧ (∀ v, out D (A,v) = expectation μ (fun j ↦ F j v)) ∧
        expectation μ (fun j ↦ failure k a r (F j)) ≤ e A

theorem mixed {D : O} {δ : ℝ} (hd : Mixed k a r δ D) :
    PairView.Approx k a r 1 δ D := by
  obtain ⟨e,he,h⟩ := hd
  refine ⟨fun _ ↦ 1,e,by simp,he,?_⟩
  intro A
  obtain ⟨J,hJ,μ,F,hu,hf,hh⟩ := h A
  have hp := PairView.combine k (F := F) (B := fun _ ↦ 1)
    (δ := fun j ↦ failure k a r (F j)) (fun j ↦ price k a r (hu j))
    (fun j ↦ Pr[= j | μ].toReal) (fun _ ↦ ENNReal.toReal_nonneg)
  simp only [hf]
  exact PairView.mono k hp (expectation_const μ 1).le hh

end

/-! ## Adaptive access approaching the full count of pairs in the exponent -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem security {j a r : ℕ → ℕ} (h : Valid j a) (hr : PairMass.Range r)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hf : ∀ᶠ i in atTop, Reads i (a i) (r i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply PairView.exact h hr P 1 D hd
  filter_upwards [hf] with i hi
  simpa only [Polynomial.eval_one,Nat.cast_one] using exact i hi

theorem coins {j a r : ℕ → ℕ} (h : Valid j a) (hr : PairMass.Range r)
    {δ : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hf : ∀ᶠ i in atTop, Mixed i (a i) (r i) (δ i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine PairView.security h P D hd ⟨r,1,δ,hr,he,?_⟩
  filter_upwards [hf] with i hi
  simpa only [Polynomial.eval_one,Nat.cast_one] using mixed i hi

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (r : ℕ → ℕ), PairMass.Range r →
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
        (∀ᶠ i in atTop, Reads i (a i) (r i) (D i)) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg,j,a,hm,ht,h,_⟩ := BlockMean.combined hl
  exact ⟨hc,hg,j,a,hm,ht,h,fun _ ↦ security h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairPaths
