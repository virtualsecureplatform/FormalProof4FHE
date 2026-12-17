import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockFix

/-! # Unused columns require only wiring and constants -/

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

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

omit [NeZero u] in
theorem fill_gates (l r : ℕ) (C : PairMasks) :
    Builds (carryWires k u l r) (pull (fillColumns k C) (carryWires k u l r)) 0 := by
  let S := carryWires k u l r
  have hc : Builds S (S ∪ Set.range (fun b : Bool ↦ fun _ : PairRows ↦ b)) 0 := by
    have h := bank (fun b : Bool ↦ fun _ : PairRows ↦ b) (Builds.constant S)
    rw [mul_zero] at h
    exact (Builds.wires (Set.Subset.refl S)).parallel h
  refine hc.series (Builds.wires ?_)
  rintro _ ⟨_,(⟨_,hf,rfl⟩|⟨_,hf,rfl⟩),rfl⟩
  · rcases hf with hm|hb
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
      obtain ⟨a,rfl⟩ := hi
      by_cases h : inBlock k i
      · left
        left
        refine ⟨_,Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,a,rfl⟩⟩),?_⟩
        funext X
        simp only [Function.comp_apply,fillColumns,ite_eq_left h]
      right
      refine ⟨(word l (C.1 j i)).getLsbD a.val,?_⟩
      funext X
      simp only [Function.comp_apply,fillColumns,ite_eq_right h]
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨a,rfl⟩ := hj
    exact Or.inl (Or.inl ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,a,rfl⟩),rfl⟩)
  exact Or.inl (Or.inr ⟨_,hf,rfl⟩)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
