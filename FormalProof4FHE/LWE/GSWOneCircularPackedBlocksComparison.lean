import FormalProof4FHE.LWE.GSWOneCircularPackedBlocksAgreement

/-! # From local block certificates to the full fresh GSW game -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedBlocks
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

/-! ## A uniform choice of one packed block -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable {s m : ℕ} (H : Fin s → Finset (Fin (dimension k)))

theorem chance (i : Fin s) : RareShift.chance (event k i) = 1/(s:ℝ) := by
  unfold RareShift.chance
  rw [← Finset.univ_product_univ,Finset.expect_product]
  trans 𝔼 j, if j = i then (1:ℝ) else 0
  · refine Finset.expect_congr rfl fun j _ ↦ ?_
    refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
    intro u _
    by_cases h : j = i <;> simp [event,h]
  rw [Fintype.expect_eq_sum_div_card]
  simp

variable [NeZero s]

theorem ratio :
    2 * (rounds k:ℝ) * ((allowance (band k) s:ℝ) * (1/(s:ℝ))) ≤ 1/(rounds k:ℝ) := by
  have ht : 0 < (rounds k:ℝ) := by unfold rounds; positivity
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [le_div_iff₀ ht]
  calc
    _ = 2 * (band k:ℝ) * (allowance (band k) s:ℝ) / s := by
      rw [show band k = (rounds k)^2 from rfl,Nat.cast_pow]
      ring
    _ ≤ 1 := by
      rw [div_le_iff₀ hs,one_mul]
      exact_mod_cast FieldBlocks.fits (band k) s

theorem contract (hp : Packing H m) {f : Y → ℝ}
    (hf : Fractional (free k H) (chunk k H) (allowance (band k) s) f)
    (hb : ∀ v, |f v| ≤ 1) : Bound (move k H) (rounds k) (tail k) f := by
  have hu := PairCertificates.local_of_fractional _ _ _ _ (admits k H hp)
    (by positivity : 0 ≤ 1/(s:ℝ)) (fun i ↦ (chance k i).le) hf
  intro v
  refine (LocalChanges.bound _ hu (by positivity) hb (rounds k) v).trans ?_
  rw [mul_one]
  exact pow_le_pow_left₀ (by positivity) (ratio k) _

theorem mixture {ε : ℝ} (he : ∀ i v, |RareShift.step (shift k (H i)) (gap k F) v| ≤ ε)
    (v : Y) : |RareShift.step (move k H) (gap k F) v| ≤ ε := by
  unfold RareShift.step move
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun i _ ↦ he i v)

end

/-! ## From local block certificates to the full fresh GSW game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "realKey" => GSWOneCircular.real (native k) N pub χ
local notation "zeroKey" => GSWOneCircular.zero (native k) N pub χ

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable {s m : ℕ} (H : Fin s → Finset (Fin (dimension k)))

def Certified := ∀ x : ViewK,
  Fractional (free k H) (chunk k H) (allowance (band k) s) (reaction k F x)

def Determines := ∀ (x : ViewK) (v : Y), ∃ S : Finset (Fin s), S.card ≤ allowance (band k) s ∧
  ∀ w : Y, same k v w → PairPaths.Same k (away k H ∪ edges H S) w v →
    reaction k F x w = reaction k F x v

theorem certified (h : Determines k F H) : Certified k F H := by
  intro x
  apply PairCertificates.fractional
  intro v
  obtain ⟨S,hS,he⟩ := h x v
  exact ⟨S,hS,fun y hy hs ↦ he _ hy.1 (full k H hy hs)⟩

def Randomized := ∀ x : ViewK,
  ∃ (I : Type) (_ : Fintype I) (μ : ProbComp I) (f : I → Y → ℝ),
    (∀ i, Fractional (free k H) (chunk k H) (allowance (band k) s) (f i)) ∧
    (∀ i v, |f i v| ≤ 1) ∧ ∀ v, reaction k F x v = expectation μ (fun i ↦ f i v)

theorem randomized (h : Certified k F H) : Randomized k F H := by
  intro x
  exact ⟨Unit,inferInstance,pure (),fun _ ↦ reaction k F x,fun _ ↦ h x,fun _ ↦ SummaryPairs.unit k F x,
    fun _ ↦ (expectation_const _ _).symm⟩

variable [NeZero s]

theorem average (hp : Packing H m) (h : Randomized k F H) (μ : ProbComp ViewK) :
    Bound (move k H) (rounds k) (tail k) (fun v ↦ score μ (F v)) := by
  have he (v : Y) : score μ (F v) = expectation μ (fun x ↦ reaction k F x v) :=
    PartialSearch.event _ _
  simp only [he]
  apply LocalChanges.fixed
  intro x
  obtain ⟨I,hI,ν,f,hf,hb,hx⟩ := h x
  rw [funext hx]
  exact LocalChanges.fixed _ ν fun i ↦ contract k H hp (hf i) (hb i)

theorem estimate (hp : Packing H m) (h : Randomized k F H) {ε : ℝ}
    (he : ∀ i v, |RareShift.step (shift k (H i)) (gap k F) v| ≤ ε) :
    adv (F 0) ≤ (2^rounds k-1)*ε + (tail k+tail k) :=
  LocalChanges.estimate _ (SummaryPairs.subtract _ (average k F H hp h realKey)
    (average k F H hp h zeroKey)) (mixture k F H he) 0

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedBlocks
