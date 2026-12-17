import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutInterpolateSecurity

/-! # Common bit flips preserve the planted mask matrix -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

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


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

theorem ordered (i : Active) : right k l i ≠ left k l i := ne_of_gt i.val.property

theorem commute (o j : Fin n) (hj : j ≠ o) (s : Secret l) :
    clear o (toggle j s) = toggle j (clear o s) := by
  have ho := Ne.symm hj
  funext a
  by_cases ha : a = j <;> cases hs : s o <;> simp [clear,toggle,ha,hj,ho,hs]

theorem commute_up (o j : Fin n) (hj : j ≠ o) (s : Secret l) :
    raised o (toggle j s) = toggle j (raised o s) := by
  rw [raised,commute o j hj,raised]
  funext a
  by_cases ha : a = j <;> simp [toggle,ha,hj]

theorem move_body (j : Fin n) (A : Pad l) (s : Secret l) (e : Err) :
    (observation (toggle j s) A e).2 =
      (observation s A e).2 + (if s j then -A j else A j) := by
  funext a
  simp only [observation,Pi.add_apply,vecMul,dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  conv => rhs; lhs; lhs; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have he : ∑ i ∈ Finset.univ.erase j, binaryEmbed (toggle j s) i * A i a =
      ∑ i ∈ Finset.univ.erase j, binaryEmbed s i * A i a := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [toggle,binaryEmbed,Finset.ne_of_mem_erase hi]
  rw [he]
  cases hs : s j <;> simp [toggle,binaryEmbed,hs] <;> abel

theorem at_other (o j : Fin n) (hj : j ≠ o) (s : Secret l) :
    clear o s j = s j := by
  unfold clear
  split <;> simp [toggle,hj]

theorem same_matrix (o j : Fin n) (hj : j ≠ o) (A : Pad l) (s t : Secret l)
    (e u : Err) (he : s j = t j) :
    (plant o A (toggle j s) (toggle j t) e u).1 = (plant o A s t e u).1 := by
  simp only [plant,pair,commute o j hj,move_body,at_other o j hj,he,add_sub_add_right_eq_sub]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
