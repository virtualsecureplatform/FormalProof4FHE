import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanResidual

/-! # Two dimension and degree tradeoffs for the original parameters -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

open Filter

def quadraticDim (i : ℕ) := Nat.sqrt (scale i ^ 5)

theorem dim_eq : N = 2 * scale k ^ 5 := by
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]

theorem quadratic_fits : quadraticDim k ≤ N := by
  rw [dim_eq]
  have ht := Nat.sqrt_le' (scale k ^ 5)
  unfold quadraticDim
  nlinarith

theorem quadratic_room : ∀ᶠ i in atTop, room (quadraticDim i) 2 i := by
  filter_upwards [eventually_ge_atTop 4] with i hi
  have hu : quadraticDim i ^ 2 ≤ scale i ^ 5 := Nat.sqrt_le' _
  have hl : i + 1 ≤ quadraticDim i := by
    rw [quadraticDim,Nat.le_sqrt,← pow_two]
    exact Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)
  unfold room
  rw [dim_eq]
  apply Nat.le_sub_of_add_le
  nlinarith

theorem fifth_room : ∀ᶠ i in atTop, room (scale i) 5 i := by
  filter_upwards [eventually_ge_atTop 10] with i hi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold room
  rw [dim_eq]
  apply Nat.le_sub_of_add_le
  unfold scale
  ring_nf
  omega

variable (F : ∀ i, Guess i) (plan : ∀ i, Plan i) (P : Polynomial ℕ)
  (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i))

include hf in
theorem quadratic_secure (hl : Hard quadraticDim) (E : ∀ i, Order (quadraticDim i) i) :
    negligible (fun i ↦ ENNReal.ofReal (lowWins i (E i) (plan i) (F i) 2)) :=
  low_secure F hl (deg := fun _ ↦ 2) quadratic_room E plan P hf

include hf in
theorem fifth_secure (hl : Hard scale) (E : ∀ i, Order (scale i) i) :
    negligible (fun i ↦ ENNReal.ofReal (lowWins i (E i) (plan i) (F i) 5)) :=
  low_secure F hl (deg := fun _ ↦ 5) fifth_room E plan P hf

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
