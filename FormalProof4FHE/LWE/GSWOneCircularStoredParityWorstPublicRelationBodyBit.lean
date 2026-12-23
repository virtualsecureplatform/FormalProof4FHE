import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeLog
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationErrorBits

/-! # Resampling just the low bit of each public body -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
abbrev Flags := Fin pub → Bool
abbrev Padding := Mat (modulus k) N N
local notation "vec" => Fin pub → R

def bit (x : R) := decide ((parity k x).val = 1)
def digit (b : Bool) : R := if b then 1 else 0
def flags (X : Batch k) : Flags k := fun j ↦ bit k (X.2 (row j))
def put (x : R) (b : Bool) := x - digit k (bit k x) + digit k b

theorem read_put (x : R) (b : Bool) : bit k (put k x b) = b := by
  have h : parity k (digit k (bit k x)) = parity k x := by
    unfold digit bit
    rw [apply_ite (parity k),map_one,map_zero]
    generalize parity k x = a
    revert a
    decide
  unfold bit
  rw [put,map_add,map_sub,h,sub_self,zero_add]
  cases b <;> simp [digit]
  decide

noncomputable def write (X : Batch k) (u : Flags k) : Batch k :=
  (X.1,fun j ↦ put k (X.2 j) (Function.extend (allRows k) u (fun i ↦ bit k (X.2 i)) j))

noncomputable def visible (X : Batch k) := write k X (fun _ ↦ false)

theorem at_row (X : Batch k) (u : Flags k) (j : Fin pub) :
    (write k X u).2 (row j) = put k (X.2 (row j)) (u j) := by
  change put k _ (Function.extend (allRows k) u _ (allRows k j)) = _
  rw [Function.Injective.extend_apply (allRows k).injective]

theorem outside (X : Batch k) (u : Flags k) (i : Fin M)
    (hi : i ∉ Set.range (allRows k)) : (write k X u).2 i = X.2 i := by
  have hn : ¬∃ l, allRows k l = i := hi
  simp [write,Function.extend,hn,put]

theorem read_write (X : Batch k) (u : Flags k) : flags k (write k X u) = u := by
  funext j
  rw [flags,at_row,read_put]

theorem write_self (X : Batch k) : write k X (flags k X) = X := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  by_cases h : i ∈ Set.range (allRows k)
  · obtain ⟨j,rfl⟩ := h
    change (write k X _).2 (row j) = _
    rw [at_row,flags,put,sub_add_cancel]
    rfl
  exact outside k X _ i h

theorem overwrite (X : Batch k) (u v : Flags k) :
    write k (write k X u) v = write k X v := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  by_cases h : i ∈ Set.range (allRows k)
  · obtain ⟨j,rfl⟩ := h
    change (write k (write k X u) v).2 (row j) = (write k X v).2 (row j)
    rw [at_row,at_row,at_row,put,read_put,put,add_sub_cancel_right]
    rfl
  rw [outside k _ _ i h,outside k _ _ i h,outside k _ _ i h]

def toggle (u : Flags k) : Equiv.Perm (Flags k) where
  toFun v j := xor (u j) (v j)
  invFun v j := xor (u j) (v j)
  left_inv v := by funext j; cases h : u j <;> simp
  right_inv v := by funext j; cases h : u j <;> simp

noncomputable def flip (u : Flags k) (X : Batch k) := write k X (toggle k (flags k X) u)

theorem flip_inj (u : Flags k) : Function.Injective (flip k u) := by
  apply Function.Involutive.injective
  intro X
  have he : toggle k (toggle k (flags k X) u) u = flags k X := by
    funext j
    change xor (xor _ (u j)) (u j) = _
    cases u j <;> simp
  rw [flip,flip,read_write,he,overwrite,write_self]

theorem flip_near (u : Flags k) : nearby k s (flip k u) := by
  intro X i
  let b := Function.extend (allRows k) (toggle k (flags k X) u) (fun j ↦ bit k (X.2 j)) i
  change (centeredRepr ((binaryEmbed s ᵥ* (X.1-X.1)) i - (put k (X.2 i) b - X.2 i))).natAbs ≤ _
  rw [sub_self,vecMul_zero,Pi.zero_apply,zero_sub,put]
  have hu (a : Bool) : (centeredRepr (digit k a)).natAbs ≤ 1 := by
    cases a
    · simpa [digit] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (by decide : 0 ≤ 1)
    simpa [digit] using centeredRepr_natCast_natAbs_le (q := modulus k) 1
  rw [show -(X.2 i - digit k (bit k (X.2 i)) + digit k b - X.2 i) =
    digit k (bit k (X.2 i)) - digit k b by abel]
  refine (centeredRepr_sub_natAbs_le _ _).trans ((Nat.add_le_add (hu _) (hu _)).trans ?_)
  exact Nat.add_le_add (by change 0 < narrowPrecision k; unfold narrowPrecision scale; positivity) (chunk_pos k)


theorem resample (P : Batch k → Prop) :
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) ≤
      (expectation (key s) fun X ↦ expectation ($ᵗ Flags k) fun u ↦
        if P (write k X u) then (1:ℝ) else 0) + slack k := by
  have ht (X : Batch k) :
      (expectation ($ᵗ Flags k) fun u ↦ if P (write k X u) then (1:ℝ) else 0) =
      (expectation ($ᵗ Flags k) fun u ↦ if P (flip k u X) then (1:ℝ) else 0) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    exact congrArg (fun x : ℝ ↦ x / _) (Equiv.sum_comp (toggle k (flags k X))
      (fun u ↦ if P (write k X u) then (1:ℝ) else 0)).symm
  simp_rw [ht]
  rw [swap (key s),← expectation_const ($ᵗ Flags k) (slack k),← expectation_add]
  conv_lhs => rw [← expectation_const ($ᵗ Flags k) (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0)]
  exact Span.mono_E _ fun u ↦ permute_lower k s _ (flip_inj k u) (flip_near k s u) P

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
