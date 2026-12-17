import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSignedLift

/-! # Carries under signed SIS translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M
local notation "U" => ZMod W
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash
local notation "Yspace" => Lift.Image k


attribute [local instance] unit_modulus

theorem no_carry (x z : R) (hz : signedDigit k z)
    (h0 : low k x ≠ 0) (h1 : low k x ≠ -1) :
    cycleLow k z x = x + z := by
  have ha := (low k x).val_lt
  have hp : 0 < (low k x).val := Nat.pos_of_ne_zero (fun h ↦ h0 (by rw [← ZMod.natCast_zmod_val (low k x),h,Nat.cast_zero]))
  have hu : (low k x).val + 1 < W := by
    by_contra! h
    have he : (low k x).val + 1 = W := by omega
    have hc := congrArg (Nat.cast : ℕ → U) he
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,ZMod.natCast_self] at hc
    exact h1 (eq_neg_of_add_eq_zero_left hc)
  rw [cycleLow,splice,← low_val,← low_val,map_add]
  rcases hz with rfl|rfl|rfl
  · rw [map_zero,add_zero,add_zero,sub_add_cancel]
  · have he : low k x + 1 = (↑((low k x).val + 1 : ℕ) : U) := by simp
    rw [map_one,he,ZMod.val_natCast_of_lt hu,Nat.cast_add,Nat.cast_one]
    abel
  have he : low k x + -1 = (↑((low k x).val - 1 : ℕ) : U) := by
    rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_zmod_val,sub_eq_add_neg]
  rw [map_neg,map_one,he,ZMod.val_natCast_of_lt (by omega),Nat.cast_sub hp,Nat.cast_one]
  abel

theorem rotate_exact (hb : supported k B) (X : Batch k) (hx : ¬border k X) :
    rotate k B X = X + B := by
  have he (j : J) : entry k (rotate k B X) j = entry k X j + entry k B j := by
    rw [entry_rotate]
    exact no_carry k _ _ (hb j).1 (fun h ↦ hx ⟨j,false,h⟩) (fun h ↦ hx ⟨j,true,h⟩)
  exact Prod.ext (Matrix.ext fun i j ↦ he (some i,j)) (funext fun j ↦ he (none,j))

def visible (X : Batch k) (j : J) : R :=
  if j.2 ∈ Set.range (index k) then splice k (entry k X j) 0 else entry k X j

theorem splice_twice (x y : R) : splice k (splice k x y) 0 = splice k x 0 := by
  have hv (a : R) : low k a = (↑(a.val % W) : U) := by
    rw [← low_val,ZMod.natCast_zmod_val]
  have he : low k (splice k x y) = low k y := by
    rw [splice,map_add,map_sub,map_natCast,map_natCast,← hv,← hv,sub_self,zero_add]
  rw [splice,← low_val,he,low_val,splice,splice]
  abel

theorem rotate_visible (hb : supported k B) (X : Batch k) :
    visible k (rotate k B X) = visible k X := by
  funext j
  unfold visible
  rw [entry_rotate,cycleLow]
  split
  · exact splice_twice k _ _
  next h =>
    rw [(hb j).2 h,add_zero,splice,sub_add_cancel]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
