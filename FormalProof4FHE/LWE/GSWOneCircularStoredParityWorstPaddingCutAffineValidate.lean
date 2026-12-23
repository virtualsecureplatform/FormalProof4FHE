import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineBinding

/-! # A public validation circuit on the low rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation

noncomputable def validateLow (b : ℕ) (g : (PairRows) → Secret k) (X : PairRows) :=
  decide (lowFits k b (g X) X.1)

theorem low_residue_gates (l r a : ℕ) (hu : u = 2^l) (g : (PairRows) → Secret k)
    (hg : ∀ i, Builds (carryWires k u l r) {fun X ↦ g X i} a) (j : Edge k) :
    Has (carryWires k u l r) l (fun X ↦
      (X.1 j).2 - dotProduct (binaryEmbed (g X)) (X.1 j).1) (residueCost N l a) := by
  have hm (i : Fin N) : Has (carryWires k u l r) l (fun X ↦ (X.1 j).1 i) 0 := by
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inl ⟨_,Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,d,rfl⟩⟩),rfl⟩
  have hb : Has (carryWires k u l r) l (fun X ↦ (X.1 j).2) 0 := by
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inl ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,d,rfl⟩),rfl⟩
  have hv (i : Fin N) : Has (carryWires k u l r) l (fun X ↦
      binaryEmbed (g X) i * (X.1 j).1 i) (l*(a+0+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    exact IntervalCover.Circuit.Gates.Validation.select (hg i) (hm i)
  have ha := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hu _ hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ha
  simp only [sub_eq_add_neg]
  exact (plus hu hb (negate hu ha)).budget (by unfold residueCost; omega)

theorem validate_low_gates
    (g : ShortRows k (carryMod k) × ShortRows k D → Secret k) (J : Polynomial ℕ)
    (hg : ∀ i, Builds (carryWires k (carryMod k) (lowLength k) (upperLength k))
      {fun X ↦ g X i} (J.eval k)) (b : ℕ) :
    Builds (carryWires k (carryMod k) (lowLength k) (upperLength k))
      {validateLow k b g} ((testCost J).eval k) := by
  have h := every (fun j X ↦
    (mag ((X.1 j).2 - dotProduct (binaryEmbed (g X)) (X.1 j).1)).natAbs ≤ b)
    (fun j ↦ interval rfl (low_residue_gates k _ _ _ rfl g hg j) b)
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  have ht : validateLow k b g = fun X ↦ decide (∀ j,
      (mag ((X.1 j).2 - dotProduct (binaryEmbed (g X)) (X.1 j).1)).natAbs ≤ b) := by
    funext X
    exact decide_eq_decide.mpr Iff.rfl
  rw [ht]
  apply h.budget
  have hw : lowLength k ≤ 2*(k+1)+2*(k+1) := by
    have := Nat.sqrt_le_self k
    unfold lowLength
    omega
  simp only [testCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,residueCost,scaleCost,
    adder]
  gcongr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
