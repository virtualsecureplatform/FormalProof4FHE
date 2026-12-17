import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCyclePacking

/-! # Rank forces collisions under independent walk endpoints -/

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

variable (f : Guess k)
local notation "src" => Correction.source k

local notation "μ" => path (direction k) (duration.eval k)
local notation "Δ" => Edges k
variable (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

variable (m : ℕ)
local notation "A" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable {𝕜 : Type} [Field 𝕜] (L : Matrix (Edges k) (Edges k) 𝕜)

noncomputable def diagMass := expectation μ fun z ↦ nz (L z z)

noncomputable def jointMass := expectation μ fun z ↦ expectation μ fun w ↦ nz (L z w)

theorem joint_nonneg : 0 ≤ jointMass k L := by
  unfold jointMass expectation
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (nz_nonneg _)

theorem one_path (hm : 2 ≤ m) (i : Fin m) (g : Δ → ℝ) :
    (expectation ν fun z ↦ g (z i)) = expectation μ g := by
  have he : ∃ j : Fin m, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e ↦ by have := congrArg Fin.val e; simp [h] at this⟩
    exact ⟨⟨0,by omega⟩,fun e ↦ h (congrArg Fin.val e)⟩
  obtain ⟨j,hj⟩ := he
  simpa only [expectation_const] using two_paths k m i j hj (fun x _ ↦ g x)

theorem off_bound (i j : Fin m) :
    (expectation ν fun z ↦ outside (L.submatrix z z) i j) ≤ jointMass k L := by
  by_cases h : i = j
  · simpa only [outside,h,ite_true,expectation_const] using joint_nonneg k L
  simp only [outside,ite_eq_right h,Matrix.submatrix_apply]
  exact (two_paths k m i j h (fun x y ↦ nz (L x y))).le

theorem sample_rank (hm : 2 ≤ m) :
    (m:ℝ) * diagMass k L ≤ (L.rank:ℝ) + m * (m * jointMass k L) := by
  let d := fun z : A ↦ ∑ i, nz (L (z i) (z i))
  let o := fun z : A ↦ ∑ i, ∑ j, outside (L.submatrix z z) i j
  have hd : expectation ν d = m * diagMass k L := by
    unfold d
    rw [sum_expect]
    have hh (i : Fin m) : (expectation ν fun z ↦ nz (L (z i) (z i))) = diagMass k L :=
      one_path k m hm i (fun x ↦ nz (L x x))
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ho : expectation ν o ≤ m * (m * jointMass k L) := by
    unfold o
    simp_rw [sum_expect]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
        Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ off_bound k m L i j))
  rw [← hd]
  apply le_trans _ (add_le_add le_rfl ho)
  rw [← expectation_const ν (L.rank:ℝ),← expectation_add]
  exact Span.mono_E _ fun z ↦ (packing (L.submatrix z z)).trans
    (add_le_add (Nat.cast_le.mpr (L.rank_submatrix_le z z)) le_rfl)

theorem collision (b : ℕ) (hr : L.rank ≤ b) (hd : 1 ≤ ((b:ℝ)+1)*diagMass k L) :
    1 ≤ (2*((b:ℝ)+1)^2)^2 * jointMass k L := by
  have hm := sample_rank k (2*(b+1)^2) L (by
    have : 0 < (b+1)^2 := by positivity
    omega)
  push_cast at hm
  have hh : (L.rank:ℝ) ≤ b := by exact_mod_cast hr
  linarith only [hm,hh,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*((b:ℝ)+1)),
    Nat.cast_nonneg (α := ℝ) b]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
