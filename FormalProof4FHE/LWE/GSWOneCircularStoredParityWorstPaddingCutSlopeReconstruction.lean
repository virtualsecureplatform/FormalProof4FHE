import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeDigits

/-! # Reconstructing a product equation without dividing noisy residues -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


def deltaAt (s : Secret k) (j : Edge k) (d : ℕ → ℕ) (Y : ℕ → Equation k) (t : ℕ) :=
  phase k s (build k d Y t) - (D:T)*bit k s j + (leftOver k d t:T)*bit k s j

theorem reconstruction (s : Secret k) (j : Edge k) (d : ℕ → ℕ) (Y : ℕ → Equation k)
    (m e : ℕ) (hm : 1 ≤ m) (hd : ∀ t < w, 1 ≤ d t ∧ d t ≤ m)
    (hy : ∀ t < w, usable k s j e t (d t) (Y t)) (t : ℕ) (ht : t ≤ w) :
    (mag (deltaAt k s j d Y t)).natAbs ≤ t*(2*m*e) := by
  induction t with
  | zero =>
    simp [deltaAt,build,leftOver,carry,show D = 2^w by rfl,
      LatticeCrypto.centeredRepr_eq_valMinAbs]
  | succ t ih =>
    let z := phase k s (Y t) - ((stepWeight k t*d t:ℕ):T)*bit k s j
    have he : deltaAt k s j d Y (t+1) =
        deltaAt k s j d Y t + (times d t:T)*z := by
      unfold deltaAt z
      rw [build,map_add,map_nsmul,nsmul_eq_mul,split_weight k d t ht,Nat.cast_add,Nat.cast_mul]
      ring
    rw [he,Nat.succ_mul]
    refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (ih (by omega)) ?_)
    exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      ((centeredRepr_natCast_natAbs_le _).trans (bounded k d m hm hd t (by omega)).2)
      (hy t ht))

theorem finish (hk : 1 ≤ k) (s : Secret k) (j : Edge k) (d : ℕ → ℕ) (Y : ℕ → Equation k)
    (m e : ℕ) (hm : 1 ≤ m) (hd : ∀ t < w, 1 ≤ d t ∧ d t ≤ m)
    (hy : ∀ t < w, usable k s j e t (d t) (Y t)) :
    (mag (residual k s (productBit k s j) (build k d Y w))).natAbs ≤ w*(2*m*e)+m := by
  rw [target k hk,← add_sub_cancel_right
    (phase k s (build k d Y w) - (D:T)*bit k s j) ((leftOver k d w:T)*bit k s j)]
  refine (centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add (reconstruction k s j d Y m e hm hd hy w le_rfl) ?_)
  have hb := (bounded k d m hm hd w le_rfl).1
  have ht := (centeredRepr_natCast_natAbs_le (q := D*D) _).trans hb
  cases ha : s j.val.1 <;> cases hc : s j.val.2 <;>
    simp [bit,binaryEmbed,ha,hc,leftOver,LatticeCrypto.centeredRepr_eq_valMinAbs] at ht ⊢
  exact ht

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
