import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotChance

/-! # List recovery of a binary witness when the second matrix is hidden -/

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

noncomputable def hiddenRate (j : Fin N) (g : Finder k) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if jointKernel k j C B (g C) then (1:ℝ) else 0

theorem hidden_bound (j : Fin N) (g : Finder k) :
    Q * hiddenRate k j g ≤ collisionRate k (fun _ ↦ blank k) g := by
  rw [hiddenRate,← expectation_const_mul,collisionRate,Fintype.expect_eq_sum_div_card,
    ← SquaredBias.expectation_uniform_eq_sum_div]
  apply Span.mono_E
  intro C
  by_cases h : (g C) j = true ∧ imageOf k C (g C) = 0
  · have hn : blank k ≠ g C := fun he ↦ by
      have hh := h.1
      rw [← he] at hh
      contradiction
    have hc : collide k (fun _ ↦ blank k) g C :=
      ⟨hn,(blank_image k C).trans h.2.symm⟩
    rw [ite_eq_left hc]
    simp only [jointKernel,h.1,h.2,true_and]
    exact (hit_exact k 0 _ hn).le
  have he (B) : ¬ jointKernel k j C B (g C) := fun hx ↦ h ⟨hx.1,hx.2.1⟩
  simp only [ite_eq_right (he _),expectation_const,mul_zero]
  split <;> norm_num

variable {I : Type}

noncomputable def hiddenList (j : Fin N) (G : I → Finder k) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if ∃ a, jointKernel k j C B (G a C) then (1:ℝ) else 0

theorem hidden_union [Fintype I] (j : Fin N) (G : I → Finder k) :
    hiddenList k j G ≤ ∑ a, hiddenRate k j (G a) := by
  let F := fun a C B ↦ if jointKernel k j C B (G a C) then (1:ℝ) else 0
  change _ ≤ ∑ a, expectation matrices (fun C ↦ expectation matrices (F a C))
  rw [← Span.sum_E matrices (fun a C ↦ expectation matrices (F a C))]
  apply Span.mono_E
  intro C
  rw [← Span.sum_E matrices (fun a ↦ F a C)]
  apply Span.mono_E
  intro B
  have hn (a) : 0 ≤ F a C B := by unfold F; split <;> norm_num
  split
  next h =>
    obtain ⟨a,ha⟩ := h
    exact (show (1:ℝ) ≤ F a C B by simp [F,ha]).trans
      (Finset.single_le_sum (f := fun x ↦ F x C B) (fun x _ ↦ hn x) (Finset.mem_univ a))
  exact Finset.sum_nonneg fun a _ ↦ hn a

theorem hidden_budget [Fintype I] (j : Fin N) (G : I → Finder k) (a r : ℕ)
    (hg : ∀ i, SmallFinder k (G i) a) (hr : Fintype.card I ≤ r * Fintype.card (Y)) :
    hiddenList k j G ≤ (r:ℝ) * peak k a := by
  have hp : 0 ≤ peak k a := by
    unfold peak collisionRate
    exact Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Q)
  refine (mul_le_mul_of_nonneg_left (hidden_union k j G) (by positivity : 0 ≤ Q)).trans ?_
  rw [Finset.mul_sum]
  trans ∑ _i : I, peak k a
  · exact Finset.sum_le_sum fun i _ ↦ (hidden_bound k j (G i)).trans
      ((best_exists k a).choose_spec.choose_spec.2 (G i) _ (hg i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,mul_comm Q]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
