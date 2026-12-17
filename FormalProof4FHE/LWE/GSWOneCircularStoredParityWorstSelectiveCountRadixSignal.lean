import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixWords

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


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

def digitWeight (w : R) : S :=
  if (LatticeCrypto.centeredRepr w).natAbs < W then 0 else downWord k w

def reducedSignal : Fin M → S :=
  GSWBinaryRandomization.signal gshape (digitWeight k ∘ gwt) (binaryEmbed s)

theorem digit_small (w : R) :
    (LatticeCrypto.centeredRepr (w - upWord k (digitWeight k w))).natAbs ≤ W := by
  unfold digitWeight
  split
  · next h => rw [map_zero,sub_zero]; exact h.le
  rw [up_down,sub_sub_cancel]
  exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (chunk_pos k)).le

theorem digit_vanishes (j : Fin M) (h : (LatticeCrypto.centeredRepr (gwt j)).natAbs < W) :
    reducedSignal k s j = 0 := by
  simp only [reducedSignal,GSWBinaryRandomization.signal,Function.comp_apply,digitWeight,
    ite_eq_left h,zero_mul]

theorem digit_exact (w : R) (hw : W ∣ w.val) (hn : W ≤ (LatticeCrypto.centeredRepr w).natAbs) :
    upWord k (digitWeight k w) = w := by
  simp only [digitWeight,ite_eq_right (not_lt.mpr hn),up_down,Nat.mod_eq_zero_of_dvd hw,
    Nat.cast_zero,sub_zero]

theorem signal_small : tiny k (φ - fun j ↦ upWord k (reducedSignal k s j)) := by
  intro j
  have he := (digit_small k (gwt j)).trans (Nat.le_add_left W (narrowPrecision k))
  have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ narrowPrecision k + W := by
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (narrowPrecision k + W))
  simp only [Pi.sub_apply,reducedSignal,GSWBinaryRandomization.signal,Function.comp_apply]
  cases h : gshape j <;> simp only [monomialValue,binaryEmbed] <;>
    (try split_ifs) <;> simp only [mul_zero,mul_one,map_zero,sub_self] <;> assumption

def downMask (A : Table k) : A₀ := Matrix.of fun i j ↦ downWord k (A i j)
def upMask (A : A₀) : Table k := Matrix.of fun i j ↦ upWord k (A i j)

theorem up_product (A : A₀) (j : Fin M) :
    upWord k ((binaryEmbed s ᵥ* A) j) = (binaryEmbed s ᵥ* upMask k A) j := by
  simp only [vecMul,dotProduct,map_sum,upMask,Matrix.of_apply,binaryEmbed]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem uniform_down (F : (A₀) → ℝ) :
    (expectation ($ᵗ Table k) fun A ↦ F (downMask k A)) = expectation ($ᵗ (A₀)) F := by
  let G := fun (Y : A₀) (A : Table k) ↦ F (downMask k A + Y)
  have he (Y : A₀) : expectation ($ᵗ Table k) (G Y) =
      expectation ($ᵗ Table k) (fun A ↦ F (downMask k A)) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    refine Fintype.sum_equiv (Equiv.addRight (upMask k Y)) _ _ fun A ↦ ?_
    unfold G
    apply congrArg F
    ext i j
    simp only [Equiv.coe_addRight,downMask,upMask,Matrix.add_apply,Matrix.of_apply,down_add_up]
  conv_lhs => rw [← expectation_const ($ᵗ (A₀))
    (expectation ($ᵗ Table k) fun A ↦ F (downMask k A))]
  have hh : (fun _ : A₀ ↦ expectation ($ᵗ Table k) fun A ↦ F (downMask k A)) =
      fun Y ↦ expectation ($ᵗ Table k) (G Y) := funext fun Y ↦ (he Y).symm
  rw [hh]
  unfold G
  rw [Correction.Affine.Rigidity.Public.swap]
  conv_rhs => rw [← expectation_const ($ᵗ Table k) (expectation ($ᵗ (A₀)) F)]
  apply congrArg (expectation _)
  funext A
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  exact Fintype.sum_equiv (Equiv.addLeft (downMask k A)) _ _ fun _ ↦ rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
