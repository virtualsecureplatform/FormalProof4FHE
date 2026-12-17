import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorSquare

/-! # Disjoint blocks at any smaller dimension -/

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


theorem blocks_exist (h : n*d ≤ N) : ∃ B : Fin n → Order d k, separates k B := by
  let e : Fin n × Fin d ↪ Fin N := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  have aux (j : Fin n) : ∃ σ : Order d k, ∀ i, σ (.inl i) = e (j,i) := by
    let f := fun i ↦ e (j,i)
    have hi : Function.Injective f := fun _ _ hh ↦ congrArg Prod.snd (e.injective hh)
    let L := Equiv.ofInjective f hi
    have hc := Fintype.card_congr L
    have hh : Fintype.card (Fin (N-d)) = Fintype.card {a : Fin N // a ∉ Set.range f} := by
      rw [Fintype.card_subtype_compl,← hc]
      simp
    let E := (Equiv.sumCongr L (Fintype.equivOfCardEq hh)).trans (Equiv.sumCompl (· ∈ Set.range f))
    exact ⟨E,fun _ ↦ rfl⟩
  choose B hB using aux
  refine ⟨B,?_⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hb
  rw [hB,hB] at hv
  exact hij (congrArg Prod.fst (e.injective hv.symm))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
