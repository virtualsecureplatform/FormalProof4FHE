import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountCycle

/-! # Reading only high digits -/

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


theorem splice_word (x y : R) (d : Fin (width k)) :
    (word (width k) (splice k x y)).getLsbD d.val =
      if d.val < L then (word (width k) y).getLsbD d.val
      else (word (width k) x).getLsbD d.val := by
  have he : splice k x y = (↑(W * (x.val / W)+ y.val % W : ℕ) : R) := by
    have h := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div x.val W)
    rw [Nat.cast_add,ZMod.natCast_zmod_val] at h
    rw [splice,Nat.cast_add,sub_eq_iff_eq_add'.mpr h.symm]
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true d.isLt,Bool.true_and]
  rw [he,ZMod.val_natCast]
  have hm (a : ℕ) : a % modulus k = a % 2 ^ width k := by unfold modulus width; rfl
  rw [hm]
  rw [Nat.testBit_mod_two_pow,
    decide_eq_true d.isLt,Bool.true_and,show W = 2^L by rfl,
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  split
  · rename_i h
    simp [Nat.testBit_mod_two_pow,h]
  · rename_i h
    rw [Nat.testBit_div_two_pow]
    congr 1
    omega

theorem high_width (hk : 1 ≤ k) : width k - L = 2 * scale k := by
  unfold width GSWOneCircular.cutoff
  have h : 2 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
