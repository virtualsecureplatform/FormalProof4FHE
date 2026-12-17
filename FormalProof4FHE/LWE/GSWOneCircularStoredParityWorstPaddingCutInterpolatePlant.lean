import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodySecurity

/-! # A single batch with two planted binary explanations -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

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

def orient (o : Fin n) (a : Bool) (Y : Batch l) :=
  if a then mirror o Y else Y

def plant (o : Fin n) (A : Pad l) (s t : Secret l) (e u : Err) :=
  pair o A (observation (clear o s) A e).2 (observation (clear o t) A u).2

def raised (o : Fin n) (t : Secret l) := toggle o (clear o t)

theorem upper (o : Fin n) (t : Secret l) : raised o t o = true := by
  simp [raised,toggle,cleared]

theorem first (o : Fin n) (A : Pad l) (s t : Secret l) (e u : Err) :
    observation (clear o s) (plant o A s t e u).1 e = plant o A s t e u :=
  Prod.ext rfl (invisible o _ (cleared o s) A _ e)

theorem swapped (o : Fin n) (A : Pad l) (s t : Secret l) (e u : Err) :
    mirror o (plant o A s t e u) = plant o A t s u e :=
  reverse o A _ _

theorem second (o : Fin n) (A : Pad l) (s t : Secret l) (e u : Err) :
    observation (raised o t) (plant o A s t e u).1 u = plant o A s t e u := by
  have he := congrArg (mirror o) (first o A t s u e)
  rw [mirror_law,swapped] at he
  have hh := congrArg Prod.fst (swapped o A t s u e)
  change flipRow o (plant o A t s u e).1 = _ at hh
  rw [hh] at he
  exact he

theorem oriented (o : Fin n) (s : Secret l) (e : Err) (G : Batch l → ℝ) :
    (𝔼 A, G (observation s A e)) =
    𝔼 A, 𝔼 c, G (orient o (s o) (pair o A (observation (clear o s) A e).2 c)) := by
  cases hs : s o
  · simpa only [orient,clear,hs,Bool.false_eq_true,↓reduceIte] using real o s hs e G
  rw [← real o _ (cleared o s) e (fun Y ↦ G (orient o true Y))]
  refine Fintype.expect_equiv (flipRow o) _ _ ?_
  intro A
  have ht : toggle o (clear o s) = s := by
    rw [clear,hs,ite_eq_left (rfl : true = true)]
    exact (toggle o).left_inv s
  rw [orient,ite_eq_left (rfl : true = true),mirror_law,ht]
  exact congrArg (fun M ↦ G (observation s M e)) ((flipRow o).left_inv A).symm

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
