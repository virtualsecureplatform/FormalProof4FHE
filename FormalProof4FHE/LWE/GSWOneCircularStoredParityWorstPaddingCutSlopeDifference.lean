import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAdaptSecurity

/-! # Canceling a common hidden target in two noisy affine equations -/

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


def phase (s : Secret k) : Equation k →+ T where
  toFun y := y.2 - dotProduct (binaryEmbed s) y.1
  map_zero' := by simp
  map_add' x y := by simp only [Prod.snd_add,Prod.fst_add,dotProduct_add]; abel

def bit (s : Secret k) (j : Edge k) : T :=
  binaryEmbed s j.val.1 * binaryEmbed s j.val.2

theorem target (hk : 1 ≤ k) (s : Secret k) (j : Edge k) (y : Equation k) :
    residual k s (productBit k s j) y = phase k s y - (D:T)*bit k s j := by
  change y.2 - (_ + _) = y.2 - dotProduct (binaryEmbed s) y.1 - _
  rw [← sub_sub]
  cases ha : s j.val.1 <;> cases hb : s j.val.2 <;>
    simp [bit,productBit,binaryEmbed,ha,hb,unit_coefficient k hk]

def fits (s : Secret k) (j : Edge k) (c a : T) (e : ℕ) (y : Equation k) :=
  (mag (phase k s y - (c+a*bit k s j))).natAbs ≤ e

def stepWeight (t : ℕ) : ℕ := 2^(w-(t+1))

def usable (s : Secret k) (j : Edge k) (e t d : ℕ) (y : Equation k) :=
  (mag (phase k s y - ((stepWeight k t*d : ℕ):T) * bit k s j)).natAbs ≤ e

theorem difference (s : Secret k) (j : Edge k) (c a : T) (e t d : ℕ) (x y : Equation k)
    (hx : fits k s j c a e x) (hy : fits k s j c (a + ((stepWeight k t*d : ℕ):T)) e y) :
    usable k s j (e+e) t d (y-x) := by
  unfold usable
  rw [map_sub,show phase k s y - phase k s x - ((stepWeight k t*d : ℕ):T)*bit k s j =
    (phase k s y - (c+(a+((stepWeight k t*d : ℕ):T))*bit k s j)) -
      (phase k s x - (c+a*bit k s j)) by ring]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hy hx)

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
