import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotControl

/-! # Ordering the internal pairs of a chosen block last -/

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



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


noncomputable def internalEdges (U : Finset (Fin N)) : Finset (Edge k) :=
  Finset.univ.filter (insidePair k U)

theorem few (U : Finset (Fin N)) : (internalEdges k U).card ≤ U.card ^ 2 := by
  rw [sq,← Finset.card_product]
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro l hl
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hl).2
  exact Subtype.val_injective.injOn

theorem suffix_order {α : Type} [Fintype α] (B : Finset α) :
    ∃ σ : α ≃ Fin (Fintype.card α), ∀ a, a ∈ B ↔ Fintype.card α - B.card ≤ (σ a).val := by
  let A := {a : α // a ∉ B}
  let C := {a : α // a ∈ B}
  let e : (A ⊕ C) ≃ α := (Equiv.sumComm A C).trans (Equiv.sumCompl (· ∈ B))
  have hc : Fintype.card C = B.card := Fintype.card_coe B
  have he : Fintype.card A + Fintype.card C = Fintype.card α := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr e
  let σ := e.symm.trans ((Equiv.sumCongr (Fintype.equivFin A) (Fintype.equivFin C)).trans
    (finSumFinEquiv.trans (finCongr he)))
  refine ⟨σ,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := e.surjective a
  unfold σ
  rw [Equiv.trans_apply e.symm,Equiv.symm_apply_apply]

  cases x with
  | inl x =>
    change x.val ∈ B ↔ Fintype.card α - B.card ≤ ((Fintype.equivFin A) x).val
    have hx := ((Fintype.equivFin A) x).isLt
    exact iff_of_false x.property (by omega)
  | inr x =>
    change x.val ∈ B ↔ Fintype.card α - B.card ≤
      Fintype.card A + ((Fintype.equivFin C) x).val
    exact iff_of_true x.property (by omega)

def LastBlock (U : Finset (Fin N)) :=
  ∀ l, insidePair k U l ↔ E₀ - (internalEdges k U).card ≤ (π l).val

theorem order_exists (U : Finset (Fin N)) : ∃ σ, LastBlock k σ U := by
  obtain ⟨σ,hσ⟩ := suffix_order (internalEdges k U)
  refine ⟨σ,fun l ↦ ?_⟩
  simpa only [internalEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hσ l

theorem avoids (U : Finset (Fin N)) (h : LastBlock k π U) :
    avoidsInside k U (keep k j π (E₀ - (internalEdges k U).card)) := by
  intro l hl
  simp only [keep,decide_eq_true_eq] at hl
  by_contra! hh
  exact hl.1.not_ge ((h l).mp hh)

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
