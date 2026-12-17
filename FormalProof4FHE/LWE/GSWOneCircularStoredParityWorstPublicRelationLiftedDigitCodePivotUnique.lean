import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotHalves

/-! # Uniform matrices with a unique binary witness -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

def joint (v : Y) (S : Finset (Secret k)) (C B : CType) (t : Secret k) :=
  t ∈ S ∧ imageOf k C t = v ∧ imageOf k B t = v

noncomputable def uniqueTest (f : Guess k) (v : Y) (S : Finset (Secret k)) (C B : CType) :=
  if h : ∃! t, joint k v S C B t then responseAt k f v C (Classical.choose h) else 0

theorem unique_sum (f : Guess k) (v : Y) (S : Finset (Secret k)) (C B : CType) :
    (∑ t ∈ S, weight k f v C t * ticket k v S C B t) = uniqueTest k f v S C B := by
  have hn (t) (ht : t ∈ S) (hx : weight k f v C t * ticket k v S C B t ≠ 0) :
      joint k v S C B t ∧ alone k v S C B t := by
    by_cases h : alone k v S C B t
    · refine ⟨⟨ht,?_,?_⟩,h⟩
      · by_contra hc
        simp [weight,hit,hc] at hx
      by_contra hb
      simp [ticket,h,hit,hb] at hx
    simp [ticket,h] at hx
  unfold uniqueTest
  split
  next h =>
    let t := Classical.choose h
    have hs : joint k v S C B t ∧ ∀ u, joint k v S C B u → u = t := Classical.choose_spec h
    have ha : alone k v S C B t := fun u hu hc hb ↦ hs.2 u ⟨hu,hc,hb⟩
    rw [Finset.sum_eq_single_of_mem t hs.1.1]
    · simp [weight,ticket,ha,hit,hs.1.2.1,hs.1.2.2,t]
    intro u hu he
    exact by_contra fun hx ↦ he (hs.2 u (hn u hu hx).1)
  next h =>
    apply Finset.sum_eq_zero
    intro t ht
    by_contra hx
    obtain ⟨ha,hb⟩ := hn t ht hx
    exact h ⟨t,ha,fun u hu ↦ hb u hu.1 hu.2.1 hu.2.2⟩

theorem isolated_law (f : Guess k) (v : Y) (S : Finset (Secret k)) :
    isolatedRate k f v S =
      expectation matrices fun C ↦ expectation matrices fun B ↦ uniqueTest k f v S C B := by
  apply congrArg (expectation matrices)
  funext C
  simp_rw [← unique_sum]
  rw [matrix_sum k S (fun t B ↦ weight k f v C t * ticket k v S C B t)]
  simp only [isolatedAt,expectation_const_mul]

noncomputable def uniqueRate (f : Guess k) (i : Fin D) (j : Fin N) :=
  (isolatedRate k f (pivot i) (side k j true) + isolatedRate k f (pivot i) (side k j false)) / 2

theorem unique_bounds (f : Guess k) (i : Fin D) (j : Fin N) :
    2 * uniqueRate k f i j ≤ naturalRate k f (pivot i) ∧
    naturalRate k f (pivot i) ≤ 8 * uniqueRate k f i j + 8 * (1/Q) := by
  let _ : Fact (1 < modulus k) := ⟨by unfold modulus; exact one_lt_pow₀ (by decide) (by unfold scale; positivity)⟩
  have hn : (0 : Y) ≠ pivot i := by
    intro he
    simpa [pivot] using congrFun he i
  have h (b) := half_bounds k f (pivot i) hn _ (sides_half k j b)
  rw [← half_split k f _ j,uniqueRate]
  constructor
  · linarith only [(h true).1,(h false).1]
  rw [show 8 * (1/Q) = 2 * (4/Q) by ring]
  linarith only [(h true).2,(h false).2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
