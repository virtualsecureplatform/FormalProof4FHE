import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveEmbed

/-! # Collision resistance of the random code on binary secrets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



abbrev Finder (j : ℕ) :=
  Matrix (Fin (dimension j)) (Fin (size j)) (ZMod (modulus j)) → Secret j

def SmallFinder (F : Finder k) (a : ℕ) : Prop :=
  ∀ i, Builds (codeWires k) {fun C ↦ F C i} a

variable (F G : Finder k)

def collide (C : CType) : Prop :=
  F C ≠ G C ∧ binaryEmbed (F C) ᵥ* C = binaryEmbed (G C) ᵥ* C

noncomputable def collisionRate :=
  𝔼 C, if collide k F G C then (1:ℝ) else 0

def extract : RelationSolver k := fun C ↦ delta k (F C) (G C)

theorem collision_bound : collisionRate k F G ≤ relationRate k (extract k F G) := by
  apply Finset.expect_le_expect
  intro C _
  by_cases h : collide k F G C
  · have hs : relationOK k (extract k F G) C := by
      refine ⟨?_,?_,?_⟩
      · intro he
        exact h.1 (delta_injective k (F C) (by simp [extract,delta] at he ⊢; exact he.symm))
      · rw [extract,delta,sub_vecMul,h.2,sub_self]
      intro i
      have hu : (LatticeCrypto.centeredRepr (1:R)).natAbs ≤ wideRadius k := by
        have hb := TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 1
        rw [Nat.cast_one] at hb
        exact hb.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
      have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ wideRadius k := by
        simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
          (Nat.zero_le (wideRadius k))
      cases hf : F C i <;> cases hg : G C i <;>
        simp [extract,delta,binaryEmbed,hf,hg,hu,hz,LatticeCrypto.centeredRepr_natAbs_neg]
    simp [hs,h]
  simp only [ite_eq_right h]
  split <;> norm_num

noncomputable def extractPoly (B : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let a := w*(B+0+1)
  let u := w*(4*w+2)
  a + (a + w*(2*u)) + u

theorem extract_gates (B : Polynomial ℕ) (hf : SmallFinder k F (B.eval k))
    (hg : SmallFinder k G (B.eval k)) (i : Fin N) :
    Has (codeWires k) W (fun C ↦ extract k F G C i) ((extractPoly B).eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  let a := W*(B.eval k+0+1)
  have hp : (extractPoly B).eval k = a + (a + scaleCost W) + adder W := by
    simp only [a,extractPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
    rfl
  rw [hp]
  simp only [extract,delta,Pi.sub_apply,sub_eq_add_neg]
  exact plus hq (IntervalCover.Circuit.Gates.Validation.select (hg i) (constant (1:R)))
    (negate hq (IntervalCover.Circuit.Gates.Validation.select (hf i) (constant (1:R))))

theorem collision_secure (hl : Hard depth) (B : Polynomial ℕ) (A L : ∀ j, Finder j)
    (ha : ∀ j, SmallFinder j (A j) (B.eval j)) (hl' : ∀ j, SmallFinder j (L j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (collisionRate j (A j) (L j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (collision_bound j _ _))
    (relation_secure (uniformSIS_of_binary hl) (extractPoly B) _
      (fun j ↦ extract_gates j _ _ B (ha j) (hl' j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
