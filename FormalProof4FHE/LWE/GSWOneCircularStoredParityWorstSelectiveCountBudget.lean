import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSecurity

/-! # Explicit measurement budgets and the unrestricted recovery game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical


theorem bits_bound (hk : 31 ≤ k) : Nat.log 2 N + 1 ≤ k := by
  have hn : N = 2 * (k+1)^5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn]
  clear hn
  apply Nat.log_lt_of_lt_pow
  · positivity
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hh : (k+1+1)^5 ≤ 2*(k+1)^5 := by
      have he : 32*(k+1+1) ≤ 33*(k+1) := by omega
      have h := Nat.pow_le_pow_left he 5
      rw [Nat.mul_pow,Nat.mul_pow] at h
      exact Nat.le_of_mul_le_mul_left
        (h.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))) (by decide)
    rw [pow_succ 2 k]
    omega

theorem charge_bound (hk : 31 ≤ k) : charge k + k ≤ scale k ^ 4 := by
  have he := Nat.mul_le_mul_left (size k) (bits_bound k hk)
  have hd : k ≤ size k :=
    (Nat.le_succ k).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  unfold charge
  rw [show scale k ^ 4 = size k * k + size k by unfold size scale; ring]
  exact Nat.add_le_add he hd

noncomputable def incidentGame (T : Finset (Fin N)) :=
  countGame k (incident k T) f (incident_affine k T).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2)

variable (S : ∀ j, Finset (Fin (dimension j)))

theorem incident_transfer (hl : Hard size) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - incidentGame j (F j) (S j)|) := by
  have he (j : ℕ) : incidentGame j (F j) (S j) =
      compressedRate j (incident j (S j)) (F j) (incidentSlope j (S j)) :=
    (count_law j _ _ _ _ _ (incident_affine j (S j)).choose_spec).symm
  simp_rw [he]
  exact transfer hl B _ F hf _

theorem circular_iff_counts (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (incidentGame j (F j) (S j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (incident_transfer S hl B F hf) (hw B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (incident_transfer S hl B F hf) (h B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
