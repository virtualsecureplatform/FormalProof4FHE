import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBit
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # A prediction bias matrix on a polynomial array of translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

noncomputable def biasMatrix (z : Arr) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ bitBias k D i (z b - z a)

noncomputable def off (z : Arr) (a b : Fin m) :=
  if a = b then 0 else |biasMatrix k D i m z a b|

noncomputable def spill (z : Arr) := ∑ a, ∑ b, off k D i m z a b

theorem off_nonneg (z : Arr) (a b : Fin m) : 0 ≤ off k D i m z a b := by
  unfold off
  split
  · exact le_rfl
  exact abs_nonneg _

theorem spill_nonneg (z : Arr) : 0 ≤ spill k D i m z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ off_nonneg _ _ _ _ _ _ _

theorem pair_bias_nonneg : 0 ≤ pairBias k D i := by
  unfold pairBias expectation
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))

theorem spill_bound :
    expectation ν (spill k D i m) ≤ ((m*m:ℕ):ℝ) * pairBias k D i := by
  have hu (a b : Fin m) :
      (expectation ν fun z ↦ off k D i m z a b) ≤ pairBias k D i := by
    by_cases h : a = b
    · simp only [off,h,ite_true,expectation_const]
      exact pair_bias_nonneg _ _ _
    simp only [off,ite_eq_right h,biasMatrix,Matrix.of_apply]
    exact (two_paths k m _ _ h (fun u v ↦ |bitBias k D i (v-u)|)).le
  unfold spill
  simp_rw [sum_expect]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
        Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ hu a b))

/-- Entrywise distance with no normalization. -/
noncomputable def distance (z : Arr) (L : Matrix (Fin m) (Fin m) ℝ) :=
  ∑ a, ∑ b, |biasMatrix k D i m z a b - L a b|

theorem nonsingular (z : Arr) (L : Matrix (Fin m) (Fin m) ℝ)
    (h : distance k D i m z L + spill k D i m z < |forecast k i D - 1/2|) :
    L.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro a
  let e := fun b ↦ |biasMatrix k D i m z a b - L a b|
  have he : ∑ b, e b ≤ distance k D i m z L :=
    Finset.single_le_sum (f := fun j ↦ ∑ b, |biasMatrix k D i m z j b - L j b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  have ho : ∑ b, off k D i m z a b ≤ spill k D i m z :=
    Finset.single_le_sum (f := fun j ↦ ∑ b, off k D i m z j b)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ off_nonneg _ _ _ _ _ _ _) (Finset.mem_univ a)
  have ht : ∑ b ∈ Finset.univ.erase a, ‖L a b‖ ≤
      ∑ b ∈ Finset.univ.erase a, (e b + off k D i m z a b) := by
    apply Finset.sum_le_sum
    intro b hb
    rw [Real.norm_eq_abs,off,ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1)]
    unfold e
    rw [abs_sub_comm]
    simpa only [sub_zero] using abs_sub_le (L a b) (biasMatrix k D i m z a b) 0
  conv_rhs at ht => rw [Finset.sum_add_distrib,Finset.sum_erase_eq_sub (Finset.mem_univ a),
    Finset.sum_erase_eq_sub (Finset.mem_univ a),show off k D i m z a a = 0 by simp [off]]
  have hd : |forecast k i D - 1/2| ≤ e a + |L a a| := by
    have hl := abs_sub_le (biasMatrix k D i m z a a) (L a a) 0
    simpa only [e,sub_zero,biasMatrix,Matrix.of_apply,sub_self,bit_zero] using hl
  rw [Real.norm_eq_abs]
  linarith

theorem rank_cost (z : Arr) (L : Matrix (Fin m) (Fin m) ℝ) (hr : L.rank < m) :
    |forecast k i D - 1/2| ≤ distance k D i m z L + spill k D i m z := by
  by_contra! h
  have he := Matrix.rank_mul_eq_right_of_det_ne_zero L (1 : Matrix (Fin m) (Fin m) ℝ) (nonsingular k D i m z L h)
  rw [Matrix.mul_one,Matrix.rank_one,Fintype.card_fin] at he
  exact hr.ne he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
