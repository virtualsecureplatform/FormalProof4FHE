import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucket

/-! # Removing only the low residues of shifted GSW pair pivots -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

def lowPivots (a : Offset k) (b : Body k) : Z :=
  fun u ↦ lowPart k (extract b u + a.val)

def trimmed (a : Offset k) (v : View k) : Batch k :=
  let x := read v
  (x.1,x.2 - spread (lowPivots k E a x.2))

def preview (a : Offset k) (v : View k) := save (trimmed k E a v)

theorem recover (a : Offset k) (v : View k) :
    (read (preview k E a v)).2 + spread (lowPivots k E a (read v).2) = (read v).2 := by
  simp only [preview,unpack,readView_storeTranscript,trimmed,sub_add_cancel]

theorem spread_sub (x y : Z) : spread (x-y) = spread x - spread y := by
  rw [eq_sub_iff_add_eq,← Orbit.spread_add,sub_add_cancel]

theorem extract_sub (b : Body k) (z : Z) :
    extract (b - spread z) = extract b - z := by
  funext u
  exact congrArg (fun x ↦ extract b u - x)
    (congrFun (Orbit.section_eq E g PP (Orbit.levels k) z) u)

theorem pivot_value (a : Offset k) (v : View k) (u : Pair) :
    extract (read (preview k E a v)).2 u + a.val =
      (extract (read v).2 u + a.val) - lowPart k (extract (read v).2 u + a.val) := by
  simp only [preview,unpack,readView_storeTranscript,trimmed,extract_sub,Pi.sub_apply,lowPivots]
  abel

theorem zero_residual (s : Secret k) :
    residual k E (Swap.fallback k) s = spread (Triangle.signal 0 (hiddenBits k E s)) := by
  have hz : restricted k E (Swap.fallback k) = 0 := by
    funext i
    simp [restricted_eq,Swap.fallback,binaryEmbed]
  rw [residual,hz,sub_zero,Orbit.phase]
  rfl

theorem lowPivots_shift (b : Body k) (a : Offset k) (ha : Safe k (extract b) a)
    (s : Bits D) :
    lowPivots k E a (b - spread (Triangle.signal 0 s)) =
      lowPivots k E a b - Triangle.signal 0 s := by
  funext u
  simp only [lowPivots,extract_sub,Pi.sub_apply]
  unfold Triangle.signal
  split
  · rw [pow_zero,sub_neg_eq_add,sub_neg_eq_add,add_right_comm]
    exact low_step k _ a (ha u)
  simp

theorem preview_stable (i : Idx) (a : Offset k) (v : View k)
    (ha : Safe k (Orbit.extract (grid k i) g PP (Orbit.levels k) (read v).2) a)
    (s : Secret k) :
    preview k (grid k i) a (corrected k v s (Swap.fallback k) i) =
      preview k (grid k i) a v := by
  simp only [preview,trimmed,corrected,unpack,readView_storeTranscript,revise,zero_residual]
  apply congrArg (storeTranscript g)
  refine Prod.ext rfl ?_
  dsimp only
  unfold unpack at ha
  rw [lowPivots_shift k _ _ a ha,spread_sub]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
