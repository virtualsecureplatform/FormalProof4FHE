import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingSecurity

/-! # Replacing an unused mask row with an independent body -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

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

def put (o : Fin n) (A : Pad l) (u : Err) : Pad l :=
  Matrix.of fun i ↦ if i = o then u else A i

def pair (o : Fin n) (A : Pad l) (b c : Err) : Batch l :=
  (put o A (b-c),b)

theorem reverse (o : Fin n) (A : Pad l) (b c : Err) :
    mirror o (pair o A b c) = pair o A c b := by
  apply Prod.ext
  · ext i j
    by_cases hi : i = o <;> simp [mirror,pair,flipRow,put,hi]
  · funext j
    simp [mirror,pair,put]

theorem invisible (o : Fin n) (s : Secret l) (hs : s o = false)
    (A : Pad l) (u e : Err) :
    (observation s (put o A u) e).2 = (observation s A e).2 := by
  funext j
  simp only [observation,Pi.add_apply,vecMul,dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = o <;> simp [put,hi,binaryEmbed,hs]

def offset (o : Fin n) (u : Err) : Pad l :=
  put o 0 u

theorem refresh (o : Fin n) (G : Pad l → ℝ) :
    (𝔼 A, G A) = 𝔼 A, 𝔼 u, G (put o A u) := by
  have he (A : Pad l) : (𝔼 u, G (put o A u)) = 𝔼 u, G (A + offset o u) := by
    symm
    refine Fintype.expect_equiv (Equiv.addLeft (A o)) _ _ ?_
    intro u
    congr 1
    ext i j
    by_cases hi : i = o <;> simp [offset,put,hi]
  simp_rw [he]
  rw [Finset.expect_comm]
  have ht (u : Err) : (𝔼 A, G (A + offset o u)) = 𝔼 A, G A :=
    Fintype.expect_equiv (Equiv.addRight (offset o u)) _ _ (fun _ ↦ rfl)
  simp only [ht,Finset.expect_const Finset.univ_nonempty]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
