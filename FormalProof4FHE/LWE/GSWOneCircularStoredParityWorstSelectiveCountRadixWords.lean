import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSideGap

/-! # Reducing the modulus of the full fresh batch -/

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


def radixSize := 2 ^ (width k - L)

instance radix_nonzero : NeZero (radixSize k) := ⟨by unfold radixSize; positivity⟩

local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

theorem radix_factor : W * D = modulus k := by
  unfold radixSize width modulus GSWOneCircular.weight GSWOneCircular.cutoff
  rw [← pow_add,Nat.add_sub_of_le (Nat.sub_le _ _)]

theorem radix_size (hk : 1 ≤ k) : D = 2 ^ (2 * scale k) := by
  rw [radixSize,high_width k hk]

def downWord (x : R) : S := ↑(x.val / W)

def upWord : S →+ R where
  toFun z := ↑(W * z.val)
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add,← Nat.mul_mod_mul_left _ _ _,radix_factor,ZMod.natCast_mod,
      Nat.mul_add,Nat.cast_add]

theorem up_down (x : R) : upWord k (downWord k x) = x - ↑(x.val % W) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div x.val W)
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at h
  change (↑(W * (downWord k x).val) : R) = _
  rw [downWord,ZMod.val_natCast,← Nat.mul_mod_mul_left _ _ _,radix_factor,ZMod.natCast_mod]
  exact (sub_eq_iff_eq_add'.mpr h.symm).symm

theorem down_up_low (y : S) (z : ℕ) (hz : z < W) :
    downWord k (upWord k y + z) = y := by
  have ht : W * y.val + z < modulus k := by
    rw [← radix_factor]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hz _) (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ y.val_lt)
  change (↑(((↑(W * y.val) + (z:R)) : R).val / W) : S) = _
  rw [← Nat.cast_add,ZMod.val_natCast_of_lt ht,add_comm,Nat.add_mul_div_left _ _ (chunk_pos k),
    Nat.div_eq_of_lt hz,zero_add,ZMod.natCast_zmod_val]

theorem down_add_up (x : R) (z : S) :
    downWord k (x + upWord k z) = downWord k x + z := by
  have h := down_up_low k (downWord k x + z) (x.val % W) (Nat.mod_lt _ (chunk_pos k))
  rw [map_add,up_down,show x - (↑(x.val % W) : R) + upWord k z + ↑(x.val % W) =
      x + upWord k z by abel] at h
  exact h

theorem up_splice (x : R) : upWord k (downWord k x) = splice k x 0 := by
  simp [up_down,splice]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
