import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixGame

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

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k

abbrev LowColumns (j : ℕ) := Coords j → Fin (depth j) → ZMod (radixSize j)
abbrev LowSolution (j : ℕ) := Coords j → ZMod (radixSize j)
abbrev LowSeed (j : ℕ) := Fin (rows j) → Fin (depth j) → ZMod (radixSize j)

theorem down_val (x : R) : (downWord k x).val = x.val / W := by
  rw [downWord,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (chunk_pos k),mul_comm,radix_factor]
  exact x.val_lt

theorem small_error (x : R) (hx : x ∈ support (fresh k)) :
    (LatticeCrypto.centeredRepr (downWord k x)).natAbs ≤ radius k := by
  have h := GSWOneCircular.fresh_bound k x hx
  simp only [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,
    wideRadius,min_le_iff,down_val] at h ⊢
  rcases h with h|h
  · left
    exact Nat.div_le_of_le_mul h
  right
  apply Nat.sub_le_iff_le_add.mpr
  apply le_of_mul_le_mul_left _ (chunk_pos k)
  rw [radix_factor,mul_add]
  rw [Nat.sub_le_iff_le_add] at h
  have hm := Nat.mod_add_div x.val W
  have hl := Nat.mod_lt x.val (chunk_pos k)
  by_contra! he
  have ha : radius k + x.val / W + 1 ≤ D := by
    apply Nat.lt_of_mul_lt_mul_left
    rw [mul_add,radix_factor]
    exact he
  have hh := Nat.mul_le_mul_left W ha
  rw [radix_factor,mul_add,mul_add,mul_one] at hh
  omega

theorem up_val (x : S) : (upWord k x).val = W * x.val := by
  apply ZMod.val_natCast_of_lt
  rw [← radix_factor]
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (chunk_pos k)

theorem up_norm (x : S) :
    (LatticeCrypto.centeredRepr (upWord k x)).natAbs =
      W * (LatticeCrypto.centeredRepr x).natAbs := by
  simp only [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,up_val]
  rw [← Nat.mul_min_mul_left, Nat.mul_sub,radix_factor]

theorem up_injective : Function.Injective (upWord k) := by
  have he (x : S) : downWord k (upWord k x) = x := by
    simpa using down_up_low k x 0 (chunk_pos k)
  exact Function.LeftInverse.injective (show Function.LeftInverse (downWord k) (upWord k) from he)

def reduceWord := ZMod.castHom (show D ∣ modulus k from ⟨W,by rw [mul_comm,radix_factor]⟩) S

theorem up_action (a : R) (x : S) :
    upWord k (reduceWord k a * x) = a * upWord k x := by
  have he : reduceWord k a = (↑a.val : S) :=
    (congrArg (reduceWord k) (ZMod.natCast_zmod_val a)).symm.trans (map_natCast _ _)
  rw [he,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

def reduceMatrix : Columns k →+ LowColumns k where
  toFun C := fun i j ↦ reduceWord k (C i j)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem reduce_onto : Function.Surjective (reduceMatrix k) := by
  intro C
  refine ⟨fun i j ↦ ↑(C i j).val,?_⟩
  funext i j
  change reduceWord k (↑(C i j).val) = C i j
  rw [map_natCast,ZMod.natCast_zmod_val]

def LowSolves (C : LowColumns k) (u : LowSolution k) :=
  u ≠ 0 ∧ (∀ i, (LatticeCrypto.centeredRepr (u i)).natAbs ≤ radius k) ∧
    (Matrix.of C)ᵀ *ᵥ u = 0

theorem solves_up (C : Columns k) (u : LowSolution k) :
    Solves k C (upWord k ∘ u) ↔ LowSolves k (reduceMatrix k C) u := by
  have h0 : upWord k ∘ u = 0 ↔ u = 0 := by
    constructor
    · intro h
      funext i
      apply up_injective k
      rw [Pi.zero_apply,map_zero]
      exact congrFun h i
    rintro rfl
    funext i
    simp
  have hb : Short k (upWord k ∘ u) ↔
      ∀ i, (LatticeCrypto.centeredRepr (u i)).natAbs ≤ radius k := by
    simp only [Short,Function.comp_apply,up_norm,wideRadius,
      Nat.mul_le_mul_left_iff (chunk_pos k)]
  rw [Solves,LowSolves,ne_eq,h0,hb]
  have he (j : Fin d₀) :
      (asMatrix k C *ᵥ (upWord k ∘ u)) j =
      upWord k (((Matrix.of (reduceMatrix k C))ᵀ *ᵥ u) j) := by
    simp only [asMatrix,mulVec,dotProduct,transpose_apply,Matrix.of_apply,Function.comp_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (up_action k (C i j) (u i)).symm
  have hz (x : S) : upWord k x = 0 ↔ x = 0 := by
    simpa only [map_zero] using (up_injective k).eq_iff (a := x) (b := 0)
  simp only [ne_eq,funext_iff,he,Pi.zero_apply,hz]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
