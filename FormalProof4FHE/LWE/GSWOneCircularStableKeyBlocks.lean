import FormalProof4FHE.LWE.GSWOneCircularStableKeyAverages

/-! # All block labels and stable records on a fixed fraction of the blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StableKey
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

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable {s m : ℕ} (H : Fin s → Finset (Fin (dimension k)))

def Paths (q : ℝ) :=
  ∀ x : ViewK, ∃ U : Y → Finset (Fin s), ∀ v, reaction k F x v ≠ 0 →
    (U v).card ≤ q*s ∧
    ∀ w, same k v w → PairPaths.Same k (away k H ∪ edges H (U v)) w v →
      U w = U v ∧ reaction k F x w = reaction k F x v

theorem of_paths [NeZero s] {q : ℝ} (hq : 0 ≤ q) (hp : Packing H m)
    (h : Paths k F H q) : Covered k F H q 1 0 := by
  intro x
  obtain ⟨U,hU⟩ := h x
  have hu : Records (free k H) (chunk k H) (reaction k F x) U := by
    intro v hv w hw ha
    exact (hU v hv).2 w hw.1 (PackedBlocks.full k H hw ha)
  apply StableChanges.exact_sum
  refine StableChanges.uniform _ _ _ _ (PackedBlocks.admits k H hp) hu hq
    (fun i ↦ (PackedBlocks.chance k i).le) ?_ (SummaryPairs.unit k F x)
  intro v hv
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  exact (hU v hv).1

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Prog" k:arg => Correction.Affine.Body k → ViewObserver k
local notation "Build" i:arg F:arg p:arg => Mixture (StoredParity.Circuit.wires i) F p

def Reads (q : ℝ) (D : ∀ i, ViewObserver i) :=
  ∃ P J : Polynomial ℕ, ∀ᶠ i in atTop, ∃ (F : Prog i) (B : FieldBlocks.Native i),
    F 0 = D i ∧ (∀ v, Build i (F v) (P.eval i)) ∧
    PackedSecurity.Summaries i F B.blocks (J.eval i) ∧ Paths i F B.blocks q

theorem read (hl : Hard twoWidths) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1/2)
    (D : ∀ i, ViewObserver i) (h : Reads q D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨P,J,h⟩ := h
  refine exact_security twoWidths twoWidths_fits hl P J D hu ?_
  filter_upwards [h] with i hi
  obtain ⟨F,B,h0,hg,hs,hp⟩ := hi
  have hb : 0 < 2*band i := by unfold band; positivity
  let : NeZero B.size := ⟨(hb.trans_le B.plenty).ne'⟩
  exact ⟨F,Fin B.size,inferInstance,inferInstance,B.blocks,
    ⟨h0,hg,fun j ↦ ⟨(B.packed.1 j).ge,PackedSecurity.short i F _ B.packed hs j⟩⟩,
    of_paths i F B.blocks hq B.packed hp⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ q : ℝ, 0 ≤ q → q < 1/2 → ∀ D : ∀ i, ViewObserver i, Reads q D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,fun _ hq hu ↦ read hl hq hu⟩

end

section

variable {n m l : ℕ} (B : Design n m l)

theorem total_area : n^2 ≤ 16*(B.size*(m*(m-1))) := by
  refine B.large.trans ?_
  calc
    _ = 16*((2*l*allowance l B.size)*(m*(m-1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (FieldBlocks.fits l B.size))

theorem third {U : Finset (Fin B.size)} (hs : 6 ≤ B.size) (h : U.card = B.size / 3) :
    (U.card:ℝ) ≤ 1/3 * B.size ∧ n^2 ≤ 64*(edges B.blocks U).card := by
  constructor
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast (by omega : U.card * 3 ≤ B.size)
  rw [FieldBlocks.count B.packed]
  have hu : B.size ≤ 4*U.card := by omega
  refine (total_area B).trans ?_
  calc
    _ ≤ 16*((4*U.card)*(m*(m-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    _ = _ := by ring

theorem third_exists (hs : 6 ≤ B.size) : ∃ U : Finset (Fin B.size),
    (U.card:ℝ) ≤ 1/3 * B.size ∧ n^2 ≤ 64*(edges B.blocks U).card := by
  have hu : B.size/3 ≤ (Finset.univ : Finset (Fin B.size)).card := by
    simpa using Nat.div_le_self B.size 3
  obtain ⟨U,_,he⟩ := Finset.exists_subset_card_eq hu
  exact ⟨U,third B hs he⟩

theorem native_third (k : ℕ) (hk : 9 ≤ k) : ∃ B : FieldBlocks.Native k,
    ∃ U : Finset (Fin B.size), (U.card:ℝ) ≤ 1/3 * B.size ∧
      (dimension k)^2 ≤ 64*(edges B.blocks U).card := by
  obtain ⟨D⟩ := FieldBlocks.fits_key k hk
  refine ⟨D,third_exists D (le_trans ?_ D.plenty)⟩
  have h : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by simpa using
    (show 2 ≤ k by omega))
  unfold band
  nlinarith

end

end FormalProof4FHE.LWE.GSWOneCircular.StableKey
