import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothRare

/-! # A sparse decision predicate for genuine recovery -/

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

variable (y : Known k) (x : Prediction.Bits k)
local notation "MatK" => Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k))
local notation "test" => plantedValue k (reserve k) w.order (pivotIndex k w) (assign k w y x)
local notation "idx" => anchor k w

def complete (s : S) := reindex k w (y,x,s)

theorem complete_anchor (s : S) : complete k w y x s idx = y.2 w.index := by
  simp [complete,reindex,secretRows,anchor,assign,pivotIndex]

theorem complete_inj : Function.Injective (complete k w y x) := by
  intro s t h
  exact congrArg (fun z ↦ z.2.2) ((reindex k w).injective h)

variable (P : Secret k → Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Prop)

noncomputable def accepts (C : CType) := decide (∃ s : S,
  imageOf k C (complete k w y x s) = 0 ∧ P (complete k w y x s) C)

theorem sparse_accepts (hy : y.2 w.index = true) :
    plain k (accepts k w y x P) ≤ (1/2:ℝ)^k := by
  unfold plain
  apply rare_union k (fun s C ↦ imageOf k C (complete k w y x s) = 0)
  · intro C
    split
    next he =>
      simp only [accepts,decide_eq_true_eq] at he
      obtain ⟨s,hs,_⟩ := he
      rw [ite_eq_left (show ∃ s : S, imageOf k C (complete k w y x s) = 0 from ⟨s,hs⟩)]
    split <;> norm_num
  intro s
  have hh := plain_hit k idx (complete k w y x s) ((complete_anchor k w y x s).trans hy)
  rw [← hh]
  apply Span.mono_E
  intro C
  unfold hit
  split_ifs <;> exact le_rfl

noncomputable def actual :=
  expectation mats fun C ↦ expectation hidden fun s ↦
    let t := complete k w y x s
    if P t (plantRow k idx t C) then (1:ℝ) else 0

theorem actual_le (hy : y.2 w.index = true) :
    actual k w y x P ≤ test (accepts k w y x P) y.1 := by
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro s
  let t := complete k w y x s
  change (if P t (plantRow k idx t C) then (1:ℝ) else 0) ≤
    if accepts k w y x P (plantRow k idx t C) then (1:ℝ) else 0
  split
  next h =>
    have ht : t idx = true := (complete_anchor k w y x s).trans hy
    have he : accepts k w y x P (plantRow k idx t C) := decide_eq_true
      (show ∃ r, _ from ⟨s,plant_zero k idx t ht C,h⟩)
    simp [he]
  split <;> norm_num

theorem accept_le (hy : y.2 w.index = true) :
    test (accepts k w y x P) y.1 ≤ actual k w y x P + (1/2:ℝ)^k := by
  rw [add_comm,← sub_le_iff_le_add]
  unfold plantedValue actual
  rw [swap,swap mats hidden,← SquaredBias.expectation_sub,← expectation_const hidden ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro s
  rw [← SquaredBias.expectation_sub]
  let t := complete k w y x s
  apply rare_union k (fun r C ↦ r ≠ s ∧ imageOf k (plantRow k idx t C) (complete k w y x r) = 0)
  · intro C
    let A := plantRow k idx t C
    change (if accepts k w y x P A then (1:ℝ) else 0) - (if P t A then 1 else 0) ≤ _
    by_cases h : P t A
    · rw [ite_eq_left h]
      split_ifs <;> norm_num
    rw [ite_eq_right h,sub_zero]
    split
    next he =>
      obtain ⟨r,hr,hp⟩ := of_decide_eq_true he
      have hn : r ≠ s := by rintro rfl; exact h hp
      rw [ite_eq_left (show ∃ r, r ≠ s ∧ imageOf k A (complete k w y x r) = 0 from ⟨r,hn,hr⟩)]
    split <;> norm_num
  intro r
  by_cases hr : r = s
  · simp [hr,expectation_const]
  simp only [hr,ne_eq,not_false_eq_true,true_and]
  exact le_of_eq (planted_hit k idx t (complete k w y x r)
    ((complete_anchor k w y x r).trans hy) ((complete_inj k w y x).ne (Ne.symm hr)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
