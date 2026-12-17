import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucketView

/-! # Gate bounds for bucketed control bodies -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "S" => Circuit.wires k

theorem low_wire (x : R) (i : Fin W) :
    (word W (lowPart k x)).getLsbD i.val =
      if i.val < dropped k then (word W x).getLsbD i.val else false := by
  have hx : x.val % radix k < modulus k := (Nat.mod_le _ _).trans_lt x.val_lt
  simp only [word,lowPart,ZMod.val_natCast_of_lt hx,BitVec.getLsbD_ofNat]
  simp only [radix,Nat.testBit_mod_two_pow]
  by_cases h : i.val < dropped k <;> simp [h]

theorem low_gates (j : Fin M) (a : Offset k) :
    Has S W (fun v ↦ lowPart k ((read v).2 j + a.val)) (adder W) := by
  let y := fun v : View k ↦ (read v).2 j + a.val
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hy : Has S W y (adder W) := by
    simpa only [zero_add] using! plus hq ((Homogeneous.Gates.input k).body j) (constant (a.val:R))
  rw [← Nat.add_zero (adder W)]
  apply Builds.series hy
  have he (i : Fin W) : Builds (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires W y)
      {fun v ↦ (word W (lowPart k (y v))).getLsbD i.val} 0 := by
    simp only [low_wire]
    by_cases h : i.val < dropped k
    · simp only [ite_eq_left h]
      exact single ⟨i,rfl⟩
    simp only [ite_eq_right h]
    exact .constant _ _
  simpa only [mul_zero] using! bank _ he

theorem spread_gates (a : Offset k) (j : Fin M) :
    Has S W (fun v ↦ spread (lowPivots k E a (read v).2) j) (adder W + scaleCost W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hs (x y : Fin N) :
      Has S W (fun v ↦ Orbit.scalar E (lowPivots k E a (read v).2) x y) (adder W) := by
    unfold Orbit.scalar
    cases E.symm x <;> cases E.symm y <;> simp only
    · rename_i l m
      by_cases h : l ≠ m
      · simp only [dite_eq_left h]
        exact low_gates k (Orbit.pivot E g PP (Orbit.levels k) (Triangle.slot l m h)) a
      simp only [dite_eq_right h]
      exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _).budget (Nat.zero_le _)
    all_goals exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _).budget (Nat.zero_le _)
  refine Fin.addCases (m := PP) (n := GSWQuadraticPreimageGSW.columns g N)
    (fun _ ↦ ?_) (fun c ↦ ?_) j
  · simp only [Orbit.spread,Fin.addCases_left]
    exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _).budget (Nat.zero_le _)
  simp only [Orbit.spread,Fin.addCases_right]
  cases (GSWQuadraticPreimageGSW.fullLayout g N).coordinate c with
  | none => exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _).budget (Nat.zero_le _)
  | some y => exact times hq (hs _ y) _

def bodyCost (w : ℕ) := 0+(adder w + scaleCost w + scaleCost w)+adder w

theorem trimmed_gates (a : Offset k) :
    BatchSize S W (trimmed k E a) (bodyCost W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro l j
    exact ((Homogeneous.Gates.input k).mask l j).budget (Nat.zero_le _)
  intro j
  simp only [trimmed,sub_eq_add_neg]
  exact plus hq ((Homogeneous.Gates.input k).body j) (negate hq (spread_gates k E a j))

noncomputable def previewPoly (P : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let c := w*(4*w+2)
  let d := w*(2*c)
  (Tangent.Clique.Direct.Flip.Original.size+1)*rowPolynomial*w*(0+(c+d+d)+c)+P

theorem preview_reads (a : Offset k) (u : Reader k) {P : Polynomial ℕ}
    (hu : Reads k u (P.eval k)) : Reads k (u ∘ preview k E a) ((previewPoly P).eval k) := by
  have he : pull (preview k E a) S = pull (trimmed k E a) (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull preview
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  intro i
  have hh := (hu i).subst (preview k E a)
  rw [he,show pull (preview k E a) {fun v ↦ u v i} =
    {(fun v ↦ u v i) ∘ preview k E a} from Set.image_singleton] at hh
  simp only [previewPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
    size_eq,rowPolynomial_eval]
  exact Builds.series (bundle (trimmed_gates k E a)) hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
