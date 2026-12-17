import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPermutation
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSplice

/-! # Randomizing the low digits of every mask and body -/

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

def cycleBody (X : Batch k) : Batch k :=
  (X.1,fun j ↦ cycleLow k (B.2 j) (X.2 j))

def cycleRow (a : Fin N) (X : Batch k) : Batch k :=
  (Matrix.of (fun i j ↦ if i = a then cycleLow k (B.1 i j) (X.1 i j) else X.1 i j),X.2)

theorem body_inj : Function.Injective (cycleBody k B) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  exact Prod.ext h₁
    (funext fun j ↦ cycle_injective k (B.2 j) (congrFun (congrArg Prod.snd h) j))

theorem row_inj (a : Fin N) : Function.Injective (cycleRow k B a) := by
  intro x y h
  have h₂ := congrArg Prod.snd h
  refine Prod.ext ?_ h₂
  ext i j
  have he := congrArg (fun X : Batch k ↦ X.1 i j) h
  simp only [cycleRow,Matrix.of_apply] at he
  split at he
  · exact cycle_injective k _ he
  exact he

theorem body_near : nearby k s (cycleBody k B) := by
  intro X j
  simp only [cycleBody,sub_self,vecMul_zero,zero_sub,Pi.zero_apply,Pi.sub_apply,
    LatticeCrypto.centeredRepr_natAbs_neg]
  exact (cycle_small k _ _).trans (Nat.le_add_left _ _)

theorem row_near (a : Fin N) : nearby k s (cycleRow k B a) := by
  intro X j
  have he : (binaryEmbed s ᵥ* ((cycleRow k B a X).1 - X.1)) j =
      (binaryEmbed s a : R) * (cycleLow k (B.1 a j) (X.1 a j) - X.1 a j) := by
    simp only [cycleRow,vecMul,dotProduct,Matrix.sub_apply,Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    simp
  simp only [show (cycleRow k B a X).2 = X.2 from rfl,sub_self,sub_zero,he,binaryEmbed]
  split
  · rw [one_mul]
    exact (cycle_small k _ _).trans (Nat.le_add_left _ _)
  simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
    (Nat.zero_le (narrowPrecision k + W))

def prefixCycle (m : ℕ) (X : Batch k) : Batch k :=
  (Matrix.of (fun i j ↦ if i.val < m then cycleLow k (B.1 i j) (X.1 i j) else X.1 i j),X.2)

theorem prefix_next (a : Fin N) (X : Batch k) :
    prefixCycle k B a.val (cycleRow k B a X) = prefixCycle k B (a.val + 1) X := by
  refine Prod.ext ?_ rfl
  ext i j
  simp only [prefixCycle,cycleRow,Matrix.of_apply]
  by_cases h : i = a
  · simp [h]
  simp only [ite_eq_right h]
  simp only [show i.val < a.val + 1 ↔ i.val < a.val by omega]

def replug (X : Batch k) : Batch k :=
  (Matrix.of (fun i j ↦ splice k (X.1 i j) (B.1 i j)),fun j ↦ splice k (X.2 j) (B.2 j))

theorem cycle_eq (X : Batch k) :
    prefixCycle k B N (cycleBody k B X) = replug k (X+B) X := by
  refine Prod.ext ?_ rfl
  ext i j
  simp only [prefixCycle,cycleBody,replug,cycleLow,Matrix.of_apply,ite_eq_left i.isLt,Prod.fst_add,Matrix.add_apply]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
