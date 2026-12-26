import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeReproduce

/-! # Centered densities of individual planted constraints -/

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


noncomputable def pulse (s t : Secret k) (C : CType) : ℝ :=
  if s = t then 0 else (if gap k s t C = 0 then Q else 0) - 1

theorem pulse_bias (s t : Secret k) (J : CType → ℝ) :
    (expectation matrices fun C ↦ pulse k s t C * J C) =
      (expectation matrices fun C ↦ J (plant k s t C)) - expectation matrices J := by
  by_cases h : s = t
  · subst t
    have he (C : CType) : plant k s s C = C := by simp [plant,correction,pivots]
    simp only [pulse,ite_true,zero_mul,expectation_const,he,sub_self]
  rw [plant_law k s t h]
  simp only [pulse,ite_eq_right h,sub_mul,one_mul,ite_mul,zero_mul,gap,sub_eq_zero,
    SquaredBias.expectation_sub]
  rw [← expectation_const_mul]
  refine congrArg (fun x : ℝ ↦ x - expectation matrices J) ?_
  apply congrArg (expectation _)
  funext C
  split <;> simp

theorem pulse_norm (s t : Secret k) :
    (expectation matrices fun C ↦ pulse k s t C * pulse k s t C) ≤ Q := by
  rw [pulse_bias]
  have hm := pulse_bias k s t (fun _ ↦ 1)
  simp only [mul_one,expectation_const,sub_self] at hm
  rw [hm,sub_zero]
  by_cases h : s = t
  · simp [pulse,h,expectation_const]
  have he (C : CType) : gap k s t (plant k s t C) = 0 :=
    sub_eq_zero.mpr (plant_eq k s t h C)
  simp only [pulse,ite_eq_right h,he,ite_true,expectation_const]
  exact sub_le_self _ zero_le_one

def adjust (s : Secret k) (i : Fin N) (w : Y) : CType :=
  Matrix.of fun l j ↦ if l = i then (if s i then w j else -w j) else 0

theorem gap_adjust (s t : Secret k) (i : Fin N) (w : Y) :
    gap k s t (adjust k s i w) = if s i = t i then 0 else w := by
  funext j
  simp only [gap,Pi.sub_apply,imageOf,adjust,vecMul,dotProduct,
    Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases hs : s i <;> cases ht : t i <;> simp [binaryEmbed,hs,ht]

theorem pulse_cancel (s t u : Secret k) (i : Fin N) (ht : s i ≠ t i) (hu : s i = u i)
    (C : CType) :
    ∑ w : Y, pulse k s t (C - adjust k s i w) * pulse k s u (C - adjust k s i w) = 0 := by
  have hn : s ≠ t := fun h ↦ ht (congrFun h i)
  have he (w : Y) : pulse k s u (C - adjust k s i w) = pulse k s u C := by
    simp only [pulse,gap_sub,gap_adjust,hu,ite_true,sub_zero]
  simp_rw [he]
  rw [← Finset.sum_mul]
  suffices ∑ w : Y, pulse k s t (C - adjust k s i w) = 0 by rw [this,zero_mul]
  simp only [pulse,ite_eq_right hn,gap_sub,gap_adjust,ite_eq_right ht,sub_eq_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,sub_self]

theorem pulse_zero (s t u : Secret k) (i : Fin N) (ht : s i ≠ t i) (hu : s i = u i) :
    (expectation matrices fun C ↦ pulse k s t C * pulse k s u C) = 0 := by
  let F := fun C ↦ pulse k s t C * pulse k s u C
  have h (w : Y) : ∑ C, F (C - adjust k s i w) = ∑ C, F C :=
    Equiv.sum_comp (Equiv.subRight (adjust k s i w)) F
  have hm : Q * ∑ C, F C = 0 := by
    calc
      _ = ∑ _w : Y, ∑ C, F C := by simp
      _ = ∑ w : Y, ∑ C, F (C - adjust k s i w) := Finset.sum_congr rfl fun w _ ↦ (h w).symm
      _ = 0 := by rw [Finset.sum_comm]; simp only [F,pulse_cancel k s t u i ht hu,Finset.sum_const_zero]
  rw [SquaredBias.expectation_uniform_eq_sum_div,(mul_eq_zero.mp hm).resolve_left (by positivity),
    zero_div]

theorem pulse_orthogonal (s t u : Secret k) (hne : t ≠ u) :
    (expectation matrices fun C ↦ pulse k s t C * pulse k s u C) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  by_cases h : s i = u i
  · exact pulse_zero k s t u i (by rw [h]; exact hi.symm) h
  have ht : s i = t i := by
    cases hs : s i <;> cases hu : u i <;> cases hh : t i <;> simp [hs,hu,hh] at h hi ⊢
  simp_rw [mul_comm (pulse k s t _)]
  exact pulse_zero k s u t i h ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
