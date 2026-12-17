import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniSecurity

/-! # A square root parameter when only the public width must fit -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀


def atRoot (i : ℕ) := 2*(Nat.sqrt i + 1)

theorem square_bound : 4*(k+1) ≤ atRoot k ^ 2 := by
  rw [atRoot,mul_pow]
  exact Nat.mul_le_mul_left 4 (Nat.lt_succ_sqrt' k)

theorem grows : Tendsto atRoot atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a^2)] with i hi
  by_contra! h
  have := (Nat.pow_le_pow_left h.le 2).trans hi
  have := square_bound i
  omega

theorem smaller : ∀ᶠ i in atTop, atRoot i ≤ i := by
  filter_upwards [eventually_ge_atTop 16] with i hi
  have hs : 4 ≤ Nat.sqrt i := Nat.le_sqrt.mpr hi
  have ht := Nat.le_sqrt.mp (le_refl (Nat.sqrt i))
  unfold atRoot
  nlinarith

theorem fit_root : ∀ᶠ i in atTop, LayoutFit i (atRoot i) (publicSamples i) := by
  filter_upwards [smaller,eventually_ge_atTop 1] with i hi hk
  refine ⟨le_rfl,?_,?_,hi⟩
  · rw [Disclosure.Selective.Counts.high_width i hk]
    unfold width scale
    exact le_trans (by have := square_bound i; omega : 2*(i+1) ≤ atRoot i ^ 2)
      (Nat.pow_le_pow_left (Nat.le_succ _) _)
  rw [dim_formula,dim_formula]
  gcongr

theorem small_dimension : dimension (atRoot k) ≤ 2*3^5*(k+1)^2*(Nat.sqrt k+1)*16 := by
  rw [dim_formula]
  have hl : atRoot k + 1 ≤ 3*(Nat.sqrt k+1) := by unfold atRoot; omega
  have hs : (Nat.sqrt k+1)^2 ≤ 4*(k+1) := by
    have := Nat.le_sqrt.mp (le_refl (Nat.sqrt k))
    nlinarith
  calc
    _ ≤ 2*(3*(Nat.sqrt k+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = 2*3^5*((Nat.sqrt k+1)^2)^2*(Nat.sqrt k+1) := by ring
    _ ≤ 2*3^5*(4*(k+1))^2*(Nat.sqrt k+1) := by gcongr
    _ = _ := by ring

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
