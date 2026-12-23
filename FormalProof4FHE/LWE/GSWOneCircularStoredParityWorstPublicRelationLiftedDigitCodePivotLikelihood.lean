import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotAdvice

/-! # Bounding randomized attempts on the same matrices and coins -/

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

abbrev Prior (I : Type) := HType → AType → Body k → ProbComp I

variable {I : Type} [Fintype I]

noncomputable def likelihood (j : Fin N) (G : Banks k I) (p : Prior k I) : KernelTrial k :=
  fun H E e C B ↦ expectation (p H E e) fun x ↦
    if jointKernel k j C B (G H E e x C) then (1:ℝ) else 0

theorem likelihood_nonneg (j : Fin N) (G : Banks k I) (p : Prior k I)
    (H : HType) (E : AType) (e : Body k) (C B : CType) :
    0 ≤ likelihood k j G p H E e C B := by
  conv_lhs => rw [← expectation_const (p H E e) (0:ℝ)]
  apply Span.mono_E
  intro x
  split <;> norm_num

theorem likelihood_bound (j : Fin N) (G : Banks k I) (p : Prior k I) (a : ℕ)
    (hg : Feasible k G a) :
    Q * jointMean k (likelihood k j G p) ≤ peak k a := by
  have hh (H E e) : Q * (expectation matrices fun C ↦ expectation matrices fun B ↦
      likelihood k j G p H E e C B) ≤ peak k a := by
    unfold likelihood
    simp_rw [swap matrices (p H E e)]
    rw [← expectation_const_mul]
    conv_rhs => rw [← expectation_const (p H E e) (peak k a)]
    exact Span.mono_E _ fun x ↦ (hidden_bound k j (G H E e x)).trans
      ((best_exists k a).choose_spec.choose_spec.2 _ _ (hg H E e x))
  have he := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err
    fun e ↦ hh H E e
  simp only [expectation_const_mul,expectation_const] at he
  exact he

noncomputable def scarce (f : Guess k) (v : Y) (j : Fin N) (G : Banks k I)
    (p : Prior k I) (r : ℕ) : KernelTrial k :=
  fun H E e C B ↦ if (r:ℝ) * Q * likelihood k j G p H E e C B < 1 then
    trueWin k f v j H E e C B else 0

theorem scarce_bounds (f : Guess k) (v : Y) (j : Fin N) (G : Banks k I) (p : Prior k I)
    (a r : ℕ) (hg : Feasible k G a) :
    jointMean k (scarce k f v j G p r) ≤ kernelRate k f v j ∧
    kernelRate k f v j ≤ jointMean k (scarce k f v j G p r) + (r:ℝ) * peak k a := by
  have ht (H E e C B) : 0 ≤ trueWin k f v j H E e C B ∧ trueWin k f v j H E e C B ≤ 1 := by
    unfold trueWin
    split
    · dsimp only
      split <;> norm_num
    norm_num
  rw [true_law]
  constructor
  · apply joint_mono
    intro H E e C B
    unfold scarce
    split
    · exact le_rfl
    exact (ht H E e C B).1
  let Y' : KernelTrial k := fun H E e C B ↦ (r:ℝ) * Q * likelihood k j G p H E e C B
  have h : jointMean k Y' ≤ (r:ℝ) * peak k a := by
    have he : jointMean k Y' = (r:ℝ) * Q * jointMean k (likelihood k j G p) := by
      simp only [Y',jointMean,average,expectation_const_mul]
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (likelihood_bound k j G p a hg) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← joint_add]
  apply joint_mono
  intro H E e C B
  simp only [Pi.add_apply,scarce,Y']
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (likelihood_nonneg k j G p H E e C B))
  next he =>
    rw [zero_add]
    exact (ht H E e C B).2.trans (le_of_not_gt he)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
