import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitVerified

/-! # A rank bound for a matrix with a dominant diagonal in squared norm -/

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

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


theorem trace_rank_bound {A : Matrix (Fin m) (Fin m) ℝ} (ha : A.IsHermitian) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  let ev := ha.eigenvalues
  have he : (A * A).trace = ∑ i, ev i ^ 2 := by
    let L := Matrix.diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin m → ℝ)
    have hd : A = Unitary.conjStarAlgAut ℝ _ ha.eigenvectorUnitary L := ha.spectral_theorem
    conv_lhs => rw [hd,← map_mul,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle]
    simp [L,ev,diagonal_mul_diagonal,pow_two]
  have ht : A.trace = ∑ i, ev i := ha.trace_eq_sum_eigenvalues
  rw [he,ht,ha.rank_eq_card_non_zero_eigs]
  let s := Finset.univ.filter (fun i ↦ ev i ≠ 0)
  have hs : ∑ i ∈ s, ev i = ∑ i, ev i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simpa [s] using hi
  have hc : Fintype.card {i // ha.eigenvalues i ≠ 0} = s.card := by
    simp [s,ev,Fintype.card_subtype]
  rw [hc,← hs]
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := ev)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _))
      (Nat.cast_nonneg _)

theorem near_rank (A : Matrix (Fin m) (Fin m) ℝ) (n c : ℝ)
    (hd : ∀ i, A i i = n) (ho' : ∀ i j, i ≠ j → A i j ^ 2 ≤ c) (hc : 0 ≤ c) :
    ((m:ℝ) * n)^2 ≤ 2 * (A.rank : ℝ) * (m * (n^2 + m*c)) := by
  let L := A + Aᵀ
  have hs : L.IsHermitian := by
    unfold IsHermitian L
    ext i j
    simp [add_comm]
  have ht : L.trace = m * (2*n) := by
    simp [L,Matrix.trace,hd,two_mul,mul_add]
  have hu (i j : Fin m) :
      L i j * L j i ≤ (if i=j then 4*n^2 else 0) + 4*c := by
    by_cases h : i = j
    · subst j
      simp only [L,Matrix.add_apply,Matrix.transpose_apply,hd,ite_true]
      nlinarith
    simp only [L,Matrix.add_apply,Matrix.transpose_apply,ite_eq_right h]
    nlinarith [ho' i j h,ho' j i (Ne.symm h),sq_nonneg (A i j - A j i)]
  have hv : (L * L).trace ≤ m * (4*n^2 + m*(4*c)) := by
    simpa [Matrix.trace,Matrix.mul_apply,Finset.sum_add_distrib,mul_add] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
        Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hu i j))
  have hr : (L.rank:ℝ) ≤ A.rank + (A.rank:ℝ) := by
    exact_mod_cast (show L.rank ≤ A.rank + A.rank by
      have hh : L.rank ≤ A.rank + Aᵀ.rank := by
        unfold L Matrix.rank
        rw [Matrix.mulVecLin_add]
        exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
          ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _))
      simpa only [rank_transpose] using hh)
  have he := (trace_rank_bound m hs).trans
    ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hr (by positivity)))
  rw [ht] at he
  linarith only [he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
