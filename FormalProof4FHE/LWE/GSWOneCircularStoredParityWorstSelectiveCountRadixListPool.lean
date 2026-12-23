import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixAbundantGame

/-! # Secret-indexed tests with bounded acceptance lists -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

def listBound : Prop :=
  ∀ (u : Secret k) (v : View k), (Finset.univ.filter fun t ↦ G t u v = t).card ≤ m

theorem list_total (h : listBound k m G) (u : Secret k) (X : Record k → View k) :
    (∑ t : Secret k, if central k t C ∧ G t u (X (counts k C t)) = t
      then (1:ℝ) else 0) ≤ (bandCard k:ℝ) * m := by
  let B := Finset.univ.filter fun t ↦ central k t C ∧ G t u (X (counts k C t)) = t
  let A := fun y : ShortRecord k ↦ B.filter fun t ↦ shortRecord k t C = y
  have ha (y : ShortRecord k) : (A y).card ≤ m := by
    by_cases hy : (A y).Nonempty
    · obtain ⟨x,hx⟩ := hy
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      refine le_trans (Finset.card_le_card ?_) (h u (X (counts k C x)))
      intro t ht
      obtain ⟨ht,hty⟩ := Finset.mem_filter.mp ht
      obtain ⟨hc,hr⟩ := (Finset.mem_filter.mp ht).2
      have hh := recover_record k t C x hc (Finset.mem_filter.mp hx).2.1 (hty.trans he.symm)
      rw [hh] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hy]
  have hs : B ⊆ Finset.univ.biUnion A := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  have hm : B.card ≤ bandCard k * m :=
    (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
      (by simpa only [Finset.sum_const,Finset.card_univ,band_card,smul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun y _ ↦ ha y)))
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hm

theorem list_central (h : listBound k m G) (u : Secret k) :
    (∑ t : Secret k, centralAt k (G t u) t) ≤ (bandCard k:ℝ) * m := by
  unfold centralAt
  simp_rw [← Span.sum_E]
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((bandCard k:ℝ) * m)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((bandCard k:ℝ) * m)]
  apply Span.mono_E
  intro Y
  conv_rhs => rw [← expectation_const Z ((bandCard k:ℝ) * m)]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((bandCard k:ℝ) * m)]
  apply Span.mono_E
  intro e
  exact list_total k Y m G h u (fun v ↦ save (embedRows k Y * H + E,liftRecord k v ᵥ* H + e))

theorem list_pool (h : listBound k m G) :
    (expectation secrets fun t ↦ centerPool k (G t) t) ≤ (bandCard k:ℝ) * m := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,div_le_iff₀ (by positivity)]
  unfold centerPool
  rw [Finset.sum_comm]
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Secret k)))
    (fun u _ ↦ list_central k m G h u)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
