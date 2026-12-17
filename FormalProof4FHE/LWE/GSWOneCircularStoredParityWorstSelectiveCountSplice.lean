import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountCoarse

/-! # Changing the low bits of each word -/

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

theorem chunk_pos : 0 < W := by unfold GSWOneCircular.weight; positivity

theorem chunk_dvd : W ∣ modulus k := by
  unfold GSWOneCircular.weight modulus
  exact pow_dvd_pow (2 : ℕ) (Nat.sub_le (scale k ^ 2) (2 * scale k))

def splice (x y : R) : R := x - ↑(x.val % W) + ↑(y.val % W)

def cycleLow (z x : R) : R := splice k x (x+z)

theorem cycle_small (z x : R) :
    (LatticeCrypto.centeredRepr (cycleLow k z x - x)).natAbs ≤ W := by
  let a := (x+z).val % W
  let b := x.val % W
  have ha : a < W := Nat.mod_lt _ (chunk_pos k)
  have hb : b < W := Nat.mod_lt _ (chunk_pos k)
  have he : cycleLow k z x - x = ((↑a - ↑b : ℤ) : R) := by
    simp only [cycleLow,splice,Int.cast_sub,Int.cast_natCast,a,b]
    abel
  rw [he]
  exact (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _).trans (by omega)

theorem cycle_injective (z : R) : Function.Injective (cycleLow k z) := by
  let _ : NeZero W := ⟨(chunk_pos k).ne'⟩
  let π := ZMod.castHom (chunk_dvd k) (ZMod W)
  have hv (x : R) : π x = (↑(x.val % W) : ZMod W) := by
    rw [ZMod.natCast_mod]
    exact (congrArg π (ZMod.natCast_zmod_val x)).symm.trans (map_natCast π x.val)
  have he (x : R) : π (cycleLow k z x) = π x + π z := by
    unfold cycleLow splice
    rw [map_add,map_sub,map_natCast,map_natCast,← hv,← hv,sub_self,zero_add,map_add]
  intro x y h
  have ha : π x = π y := add_right_cancel ((he x).symm.trans ((congrArg π h).trans (he y)))
  have ht (a b : R) (hh : π a = π b) : a.val % W = b.val % W := by
    rw [hv,hv] at hh
    simpa only [ZMod.val_natCast,Nat.mod_mod] using congrArg ZMod.val hh
  unfold cycleLow splice at h
  rw [ht x y ha,ht (x+z) (y+z) (by rw [map_add,map_add,ha])] at h
  exact sub_left_inj.mp (add_right_cancel h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
