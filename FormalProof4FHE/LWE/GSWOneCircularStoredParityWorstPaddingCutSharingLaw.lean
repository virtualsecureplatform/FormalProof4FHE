import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingView

/-! # Linear response checks for the zero orientation -/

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

def joint (o : Fin n) (f : Trial k l) (Y : Batch l) :=
  f.accept Y && f.accept (mirror o Y)

def part (h : Room) (y : Equation k) : Vec := fun i ↦ y.1 (Fin.castLE h.cols i)

noncomputable def glue (h : Room) (o : Fin n) (f : Trial k l) : Trial k l where
  accept := joint k o f
  answer Y := (Function.update (f.answer Y).1 (Fin.castLE h.cols o)
    ((f.answer Y).2 + (f.answer (mirror o Y)).2), (f.answer Y).2)

def eval (o : Fin n) (s : Secret l) (x : Vec) : T :=
  if s o then dotProduct (binaryEmbed (toggle o s)) x else 0

def wrong (h : Room) (o : Fin n) (F : Plans) (s : Secret l) (Y : Batch l) (x : Vec) :=
  s o = false ∧ joint k o (F x) Y = true ∧
    (¬ (mag (((F x).answer Y).2 - dotProduct (binaryEmbed s)
        (part k h ((F x).answer Y)))).natAbs ≤ rootFactor k ∨
     ¬ (mag (-((F x).answer Y).2 - dotProduct (binaryEmbed s)
        (part k h ((F x).answer (mirror o Y)) + x))).natAbs ≤ rootFactor k)

theorem dot_glue (h : Room) (o : Fin n) (s : Secret l) (f : Trial k l) (Y : Batch l) :
    dotProduct (binaryEmbed (liftBits k h s)) ((glue k h o f).answer Y).1 =
    (if s o then (f.answer Y).2 + (f.answer (mirror o Y)).2 else 0) +
    dotProduct (binaryEmbed (if s o then toggle o s else s)) (part k h (f.answer Y)) := by
  rw [← lift_dot k h, dotProduct, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
  conv => rhs; rhs; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
  rw [← add_assoc]
  congr 1
  · cases hs : s o <;> simp [glue,binaryEmbed,hs,toggle]
  · apply Finset.sum_congr rfl
    intro i hi
    have hn := Finset.ne_of_mem_erase hi
    have hc : Fin.castLE h.cols i ≠ Fin.castLE h.cols o :=
      fun e ↦ hn (Fin.ext (congrArg (@Fin.val N) e))
    cases s o <;> simp [glue,binaryEmbed,toggle,hn,hc,part]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
