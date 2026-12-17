import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFormSecurity

/-! # Swapping the two candidate LWE bodies -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing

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
open Rounded.Adaptive (left right)

def toggle (o : Fin n) : Secret l ≃ Secret l where
  toFun s i := if i = o then !s i else s i
  invFun s i := if i = o then !s i else s i
  left_inv s := by ext i; by_cases hi : i = o <;> simp [hi]
  right_inv s := by ext i; by_cases hi : i = o <;> simp [hi]

def flipRow (o : Fin n) : Pad l ≃ Pad l where
  toFun A := Matrix.of fun i j ↦ if i = o then -A i j else A i j
  invFun A := Matrix.of fun i j ↦ if i = o then -A i j else A i j
  left_inv A := by ext i j; by_cases hi : i = o <;> simp [hi]
  right_inv A := by ext i j; by_cases hi : i = o <;> simp [hi]

def mirror (o : Fin n) (Y : Batch l) : Batch l :=
  (flipRow o Y.1,Y.2 - Y.1 o)

theorem twice (o : Fin n) (Y : Batch l) : mirror o (mirror o Y) = Y := by
  apply Prod.ext
  · exact (flipRow o).left_inv Y.1
  · funext j
    simp [mirror,flipRow]

theorem mirror_law (o : Fin n) (s : Secret l) (A : Pad l) (e : Err) :
    mirror o (observation s A e) = observation (toggle o s) (flipRow o A) e := by
  refine Prod.ext rfl ?_
  funext j
  simp only [mirror,observation,Pi.sub_apply,Pi.add_apply,vecMul,dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o),
      ← Finset.add_sum_erase _ (fun i ↦ binaryEmbed (toggle o s) i * flipRow o A i j)
        (Finset.mem_univ o)]
  have he : ∑ i ∈ Finset.univ.erase o, binaryEmbed (toggle o s) i * flipRow o A i j =
      ∑ i ∈ Finset.univ.erase o, binaryEmbed s i * A i j := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [toggle,flipRow,binaryEmbed,Finset.ne_of_mem_erase hi]
  rw [he]
  cases hs : s o <;> simp [binaryEmbed,toggle,flipRow,hs] <;> abel

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
