import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotUniqueGame

/-! # Turning the unique opening into a homogeneous binary kernel condition -/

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

def jointKernel (j : Fin N) (C B : CType) (t : Secret k) :=
  t j = true ∧ imageOf k C t = 0 ∧ imageOf k B t = 0

def restoreRow (v : Y) (j : Fin N) (C : CType) := C - adjust k (blank k) j v

theorem restore_joint (v : Y) (j : Fin N) (C B : CType) :
    joint k v (side k j true) (restoreRow k v j C) (restoreRow k v j B) =
      jointKernel k j C B := by
  funext t
  apply propext
  cases h : t j <;> simp [joint,jointKernel,side,restoreRow,image_adjust,h]

noncomputable def kernelTest (f : Guess k) (v : Y) (j : Fin N) (C B : CType) :=
  if h : ∃! t, jointKernel k j C B t then
    responseAt k f v (restoreRow k v j C) (Classical.choose h) else 0

noncomputable def kernelRate (f : Guess k) (v : Y) (j : Fin N) :=
  expectation matrices fun C ↦ expectation matrices (kernelTest k f v j C)

theorem kernel_law (f : Guess k) (v : Y) (j : Fin N) :
    kernelRate k f v j = isolatedRate k f v (side k j true) := by
  rw [isolated_law]
  let e := Equiv.subRight (adjust k (blank k) j v)
  apply mean_perm e
  intro C
  apply mean_perm e
  intro B
  change kernelTest k f v j C B =
    uniqueTest k f v (side k j true) (restoreRow k v j C) (restoreRow k v j B)
  unfold uniqueTest kernelTest
  rw [restore_joint]

theorem half_nonneg (f : Guess k) (v : Y) (S : Finset (Secret k)) :
    0 ≤ halfRate k f v S := by
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  exact Span.mono_E matrices fun C ↦ mul_nonneg (by positivity : 0 ≤ 1 / Q)
    (Finset.sum_nonneg fun t _ ↦ weight_nonneg k f v C t)

theorem all_true_sides (f : Guess k) (v : Y) (hv : (0 : Y) ≠ v) :
    naturalRate k f v ≤ ∑ j : Fin N, halfRate k f v (side k j true) := by
  unfold halfRate
  rw [← Span.sum_E matrices (fun j C ↦ (1 / Q) * loadAt k f v (side k j true) C),
    naturalRate,← expectation_const_mul]
  apply Span.mono_E
  intro C
  rw [SquaredBias.expectation_uniform_eq_sum_div,size_identity,← Finset.mul_sum]
  simp only [loadAt,side,Finset.sum_filter]
  rw [Finset.sum_comm,mul_div_assoc',Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : blank k = t
  · subst t
    simp [blank_image,hv,blank]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
  have h : t j = true := by simpa [blank] using hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i ↦ if t i then weight k f v C t else 0)
    (fun i _ ↦ by split; exact weight_nonneg k f v C t; exact le_rfl)
    (Finset.mem_univ j)) (by positivity : 0 ≤ 1/Q))
  simp only [h,ite_true,weight,hit]
  split <;> field_simp <;> simp

theorem pivot_nonzero (i : Fin D) : (0 : Y) ≠ pivot i := by
  let _ : Fact (1 < modulus k) := ⟨by unfold modulus; exact one_lt_pow₀ (by decide) (by unfold scale; positivity)⟩
  intro he
  simpa [pivot] using congrFun he i

theorem kernel_upper (f : Guess k) (i : Fin D) (j : Fin N) :
    kernelRate k f (pivot i) j ≤ naturalRate k f (pivot i) := by
  rw [kernel_law,← half_split k f _ j]
  exact (half_bounds k f _ (pivot_nonzero k i) _ (sides_half k j true)).1.trans
    (le_add_of_nonneg_right (half_nonneg k f _ _))

theorem kernel_peak (f : Guess k) (i : Fin D) :
    ∃ j : Fin N, naturalRate k f (pivot i) ≤ (N:ℝ) *
      (4 * kernelRate k f (pivot i) j + 4 * (1/Q)) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (kernelRate k f (pivot i)) Finset.univ_nonempty
  refine ⟨j,(all_true_sides k f _ (pivot_nonzero k i)).trans ?_⟩
  conv_rhs => lhs; rw [← Fintype.card_fin N, ← Finset.card_univ]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro l hl
  have hh := (half_bounds k f _ (pivot_nonzero k i) _ (sides_half k l true)).2
  rw [← kernel_law] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hj l hl) (by norm_num)) ?_)
  exact le_of_eq (by ring)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
