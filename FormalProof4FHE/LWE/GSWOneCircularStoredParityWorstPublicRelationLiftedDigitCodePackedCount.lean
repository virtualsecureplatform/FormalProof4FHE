import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedMask

/-! # Bounding capped probability by distinct fixed points -/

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

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable (p : Plan k) (f : Guess k) (r : Generator k)
  (c : Secret k → View k → ℝ) (hc : ∀ s v, 0 ≤ c s v)
include hc

theorem cap_lower {m : ℕ} (i : Fin m) :
    capMean k p f r c ≤ (𝔼 a, probeMean k p f r a i) + m * baseMean k c := by
  have h : (𝔼 a, probeMean k p f r a i) =
      baseMean k (fun _ v ↦ 𝔼 a, Sampler.score (Feedback.step k p f v) (r v) a i) := by
    simp only [probeMean,baseMean,expectation,← Finset.mul_expect,Finset.expect_sum_comm]
  rw [h,capMean,← base_times,base_additive]
  exact base_mono k fun s v ↦ Sampler.Capped.bound _ _ _ (hc s v) _

theorem cap_finite (m : ℕ) (hm : 0 < m) :
    ∃ (a : Seeds N m) (i : Fin m), capMean k p f r c ≤ 1/(m:ℝ) +
      (|probeMean k p f r a i - refRate k p f r a i| + m * baseMean k c) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F := fun z : Seeds N m × Fin m ↦ |probeMean k p f r z.1 z.2 - refRate k p f r z.1 z.2|
  obtain ⟨⟨a,i⟩,_,ha⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨a,i,?_⟩
  have h : capMean k p f r c ≤ (𝔼 j : Fin m, 𝔼 y, probeMean k p f r y j) + m * baseMean k c := by
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) ((m:ℝ) * baseMean k c),
      ← Finset.expect_add_distrib]
    exact Finset.le_expect Finset.univ_nonempty fun j _ ↦ cap_lower k p f r c hc j
  rw [Finset.expect_comm] at h
  have hu (y : Seeds N m) : (𝔼 j, probeMean k p f r y j) ≤ 1/(m:ℝ) + F (a,i) := by
    have hb : (𝔼 j, refRate k p f r y j) ≤ 1/(m:ℝ) := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      exact div_le_div_of_nonneg_right (Sampler.Counting.upper k p f r y) (by positivity)
    refine le_trans ?_ (add_le_add hb le_rfl)
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) (F (a,i)),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun j _ ↦ ?_
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (ha (y,j) (Finset.mem_univ _)))
  rw [← add_assoc]
  exact h.trans (add_le_add (Finset.expect_le Finset.univ_nonempty fun y _ ↦ hu y) le_rfl)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
