import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothPadGame

/-! # Sparsity and uniqueness at the hidden dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)

open Disclosure.Selective
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback (Plan)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "A0" => Matrix (Fin N) (Fin (count k)) R
local notation "L" => Prediction.Bits k
local notation "S" => Prediction.Bits (reserve k)
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "noise" => ProbComp.sampleIID (count k) (fresh k)

variable (w : Layout k) (p : Plan k) (g : MatrixReader k)
local notation "T" => HType → A0 → Body k → Known k → ℝ
local notation "realRate" => recoveryRate k (reserve k) w.order (pivotIndex k w)
local notation "badRate" => lostRate k (reserve k) w.order (pivotIndex k w)

local notation "mats" => ($ᵗ CType)
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "hidden" => ($ᵗ S)
local notation "labels" => ($ᵗ L)

theorem rare_size : (Fintype.card S : ℝ) * (1/Q) ≤ (1/2:ℝ)^k := by
  have hq : Q = (2:ℝ)^(scale k ^ 5) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    unfold modulus size
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    congr 1
    ring
  rw [hq]
  simp only [Prediction.Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := reserve_length k
  nlinarith

variable (j : Fin (dimension k)) (t u : Secret k)

theorem plain_hit (ht : t j = true) :
    expectation mats (hit k 0 t) = 1/Q := by
  have h := plant_mean k j t ht (fun _ ↦ 1)
  rw [expectation_const] at h
  exact (eq_div_iff (by positivity : Q ≠ 0)).mpr ((mul_comm _ _).trans h.symm)

theorem different_row (i : Fin N) (ht : t i = true) (hu : u i = false) :
    expectation mats (coincides k t u) = 1/Q := by
  have he (C : CType) : (∑ z : Fin (size k) → R, coincides k t u (restoreRow k z i C)) = 1 := by
    have hx (z : Fin (size k) → R) : imageOf k C t + z = imageOf k C u ↔
        z = imageOf k C u - imageOf k C t := by rw [add_comm,eq_sub_iff_add_eq]
    simp only [coincides,restoreRow,image_adjust,ht,hu,ite_true,Bool.false_eq_true,
      ite_false,hx,Finset.sum_ite_eq',Finset.mem_univ]
  have hv : (expectation mats fun C ↦ expectation ($ᵗ (Fin (size k) → R)) fun z ↦
      coincides k t u (restoreRow k z i C)) = 1/Q := by
    simp only [SquaredBias.expectation_uniform_eq_sum_div,he]
    simp
  rw [swap] at hv
  simp only [translate_input,expectation_const] at hv
  exact hv

theorem planted_hit (hu : u j = true) (hne : t ≠ u) :
    (expectation mats fun C ↦ hit k 0 u (plantRow k j t C)) = 1/Q := by
  have he (C : CType) : hit k 0 u (plantRow k j t C) = coincides k t u C := by
    simp only [hit,plantRow,restoreRow,image_adjust,hu,ite_true,← sub_eq_add_neg,
      sub_eq_zero,coincides,eq_comm (a := imageOf k C t)]
  simp_rw [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases ht : t i <;> cases hv : u i <;> simp [ht,hv] at hi
  · have hh : coincides k t u = coincides k u t := by
      funext C
      simp [coincides,eq_comm]
    rw [hh]
    exact different_row k u t i hv ht
  exact different_row k t u i ht hv

theorem rare_union (P : S → CType → Prop) (F : CType → ℝ)
    (hf : ∀ C, F C ≤ if ∃ s, P s C then 1 else 0)
    (hp : ∀ s, (expectation mats fun C ↦ if P s C then (1:ℝ) else 0) ≤ 1/Q) :
    expectation mats F ≤ (1/2:ℝ)^k := by
  let G := fun s C ↦ if P s C then (1:ℝ) else 0
  trans expectation mats (fun C ↦ ∑ s : S, G s C)
  · apply Span.mono_E
    intro C
    refine (hf C).trans ?_
    split
    next h =>
      obtain ⟨s,hs⟩ := h
      exact (show 1 ≤ G s C by simp [G,hs]).trans (Finset.single_le_sum
        (f := fun r ↦ G r C) (fun _ _ ↦ by unfold G; split <;> norm_num) (Finset.mem_univ _))
    exact Finset.sum_nonneg fun _ _ ↦ by unfold G; split <;> norm_num
  have h : (expectation mats fun C ↦ ∑ s : S, G s C) = ∑ s : S, expectation mats (G s) := by
    simp only [SquaredBias.expectation_uniform_eq_sum_div]
    rw [Finset.sum_comm,Finset.sum_div]
  rw [h]
  refine (Finset.sum_le_sum (fun s _ ↦ hp s)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact rare_size k

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
