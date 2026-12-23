import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingCombine

/-! # Random linear masks along one coordinate -/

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

noncomputable def line (i : Active) (B : Vec) (a : T) :=
  B + Pi.single (right k l i) a

noncomputable def family (h : Room) (i : Active) (F : Plans) (B : Vec) (a : T) :=
  glue k h (left k l i) (F (line k i B a))

def base (i : Active) (B : Vec) (s : Secret l) (_ : Batch l) :=
  eval k (left k l i) s B

theorem change_one (h : Room) (s : Secret l) (i : Active) (B : Vec) (a : T) :
    eval k (left k l i) s (line k i B a) =
      eval k (left k l i) s B + a*bit k (liftBits k h s) i.val := by
  have hn : right k l i ≠ left k l i := ne_of_gt i.val.property
  have hh : bit k (liftBits k h s) i.val =
      (binaryEmbed s (left k l i) : T) * binaryEmbed s (right k l i) := by
    unfold binaryEmbed
    rw [← lift_at k h s (left k l i),← lift_at k h s (right k l i)]
    rfl
  rw [hh,line,eval,eval,dotProduct_add,dotProduct_single]
  cases hs : s (left k l i) <;> simp [hs,toggle,binaryEmbed,hn,mul_comm]

theorem average_line (i : Active) (F : (Vec) → ℝ) :
    (𝔼 B, 𝔼 a, F (line k i B a)) = 𝔼 B, F B := by
  have he (a : T) : (𝔼 B, F (line k i B a)) = 𝔼 B, F B :=
    Fintype.expect_equiv (Equiv.addRight (Pi.single (right k l i) a)) _ _ (fun _ ↦ rfl)
  rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]


noncomputable def frequency (o : Fin n) (F : Plans) :=
  𝔼 Y, 𝔼 B, flag (joint k o (F B) Y = true)

theorem frequency_eq (h : Room) (i : Active) (F : Plans) :
    (𝔼 B, Gates.mean k (family k h i F B)) = frequency k (left k l i) F := by
  unfold Gates.mean frequency
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun Y _ ↦ average_line k i
    (fun B ↦ flag (joint k (left k l i) (F B) Y = true)))

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
