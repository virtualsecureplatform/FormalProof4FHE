import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotate

/-! # Uniform uniqueness after doubling the observations -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

noncomputable def rolledMasks (hk : 1 ≤ k) : Equiv.Perm (Coefficients k) where
  toFun C j i := rollBit k hk (C j i)
  invFun C j i := (rollBit k hk).symm (C j i)
  left_inv C := by funext j i; exact Equiv.symm_apply_apply _ _
  right_inv C := by funext j i; exact Equiv.apply_symm_apply _ _

noncomputable def rolled (hk : 1 ≤ k) (X : System k) : System k :=
  fun j ↦ (fun i ↦ rollBit k hk ((X j).1 i), (X j).2 + (X j).2)

theorem roll_dot (hk : 1 ≤ k) (s : Secret k) (a : VectorT) :
    (mag (dotProduct (binaryEmbed s) (fun i ↦ rollBit k hk (a i)) -
      (dotProduct (binaryEmbed s) a + dotProduct (binaryEmbed s) a))).natAbs ≤ N := by
  rw [← dotProduct_add,← dotProduct_sub]
  unfold dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin N, 1) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  simp only [binaryEmbed,Pi.sub_apply,Pi.add_apply]
  split
  · rw [one_mul]
    exact roll_error k hk _
  simp [LatticeCrypto.centeredRepr_eq_valMinAbs]

theorem roll_fits (hk : 1 ≤ k) (s : Secret k) (X : System k) (b : ℕ)
    (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b)
    (hr : ∀ j, let r := residual k s (productBit k s j) (X j)
        lower k (r + r) = lower k (e j + e j)) :
    fitsLow k s (rolled k hk X) (2*b + N) := by
  intro j
  let d := dotProduct (binaryEmbed s) (fun i ↦ rollBit k hk ((X j).1 i)) -
    (dotProduct (binaryEmbed s) (X j).1 + dotProduct (binaryEmbed s) (X j).1)
  refine ⟨e j + e j - d,?_,?_⟩
  · rw [two_mul]
    exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (he j) (he j)))
      (roll_dot k hk s _))
  simp only [rolled,offsetBody]
  rw [map_add,map_sub,← hr j]
  simp only [d,residual,map_add,map_sub,lower_embed]
  abel

theorem roll_cut (hk : 1 ≤ k) (C : Coefficients k) (s : Secret k)
    (e : NoiseT) (v : Edge k → Bool) (b : ℕ) (he : ∀ j, (mag (e j)).natAbs ≤ b) :
    fitsLow k s (rolled k hk (cutSystem k C s e v)) (2*b+N) := by
  apply roll_fits k hk s _ b e he
  intro j
  dsimp only
  rw [cut_phase k hk]
  have ht (z : Bool) : lower k ((if z then halfDigit k else 0) +
      (if z then halfDigit k else 0)) = 0 := by
    cases z <;> simp [twice_half k hk,lower_embed]
  rw [show ∀ x y z : T, x-y+z+(x-y+z) = (x+x)-(y+y)+(z+z) from by intros; abel,
    map_add,map_sub,ht,ht,sub_zero,zero_add]

theorem roll_consistent (hk : 1 ≤ k) (s : Secret k) (X : System k) (b : ℕ)
    (h : consistent k s X b) : fitsLow k s (rolled k hk X) (2*b+N) :=
  roll_fits k hk s X b _ h (fun _ ↦ rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
