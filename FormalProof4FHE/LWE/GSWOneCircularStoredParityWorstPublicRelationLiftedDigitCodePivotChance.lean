import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotSingleton

/-! # The unique anchored binary kernel event has constant probability -/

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

noncomputable def kernelChance (j : Fin N) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if ∃! t, jointKernel k j C B t then (1:ℝ) else 0

theorem singleton_sum (v : Y) (S : Finset (Secret k)) (C B : CType) :
    (∑ t ∈ S, hit k v t C * ticket k v S C B t) =
      if ∃! t, joint k v S C B t then (1:ℝ) else 0 := by
  have hn (t) (ht : t ∈ S) (hx : hit k v t C * ticket k v S C B t ≠ 0) :
      joint k v S C B t ∧ alone k v S C B t := by
    by_cases h : alone k v S C B t
    · refine ⟨⟨ht,?_,?_⟩,h⟩
      · by_contra hc
        simp [hit,hc] at hx
      by_contra hb
      simp [ticket,h,hit,hb] at hx
    simp [ticket,h] at hx
  split
  next h =>
    obtain ⟨t,ht,hu⟩ := h
    have ha : alone k v S C B t := fun u hm hc hb ↦ hu u ⟨hm,hc,hb⟩
    rw [Finset.sum_eq_single_of_mem t ht.1]
    · simp [ticket,ha,hit,ht.2.1,ht.2.2]
    intro u hm he
    exact by_contra fun hx ↦ he (hu u (hn u hm hx).1)
  next h =>
    apply Finset.sum_eq_zero
    intro t ht
    by_contra hx
    obtain ⟨ha,hb⟩ := hn t ht hx
    exact h ⟨t,ha,fun u hu ↦ hb u hu.1 hu.2.1 hu.2.2⟩

theorem kernel_chance_law (j : Fin N) (v : Y) :
    kernelChance k j = ∑ t ∈ side k j true, singletonMass k v (side k j true) t := by
  let S := side k j true
  let e := Equiv.subRight (adjust k (blank k) j v)
  trans expectation matrices fun C ↦ expectation matrices fun B ↦
    if ∃! t, joint k v S C B t then (1:ℝ) else 0
  · apply mean_perm e
    intro C
    apply mean_perm e
    intro B
    rw [show joint k v S (e C) (e B) = jointKernel k j C B from restore_joint k v j C B]
  simp_rw [← singleton_sum]
  have he (C) := matrix_sum k S (fun t B ↦ hit k v t C * ticket k v S C B t)
  simp_rw [he]
  simp only [expectation_const_mul]
  exact matrix_sum k S (fun t C ↦ hit k v t C * expectation matrices fun B ↦ ticket k v S C B t)

theorem kernel_chance_lower (i : Fin D) (j : Fin N) :
    1/4 ≤ kernelChance k j := by
  rw [kernel_chance_law k j (pivot i)]
  trans ∑ _t ∈ side k j true, 1 / (2 * Q^2)
  · rw [Finset.sum_const,nsmul_eq_mul,sides_half]
    exact le_of_eq (by field_simp; ring)
  apply Finset.sum_le_sum
  intro t ht
  apply singleton_lower k _ (pivot_nonzero k i) _ (sides_half k j true) t
  intro h
  subst t
  simp [side,blank] at ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
