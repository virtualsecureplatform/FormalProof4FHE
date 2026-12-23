import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexPrice

/-! # Accounting for input-dependent sets of fully exposed vertices -/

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


def matchingOn (U : Finset (Fin N)) (s t : Secret k) :=
  ∀ i ∈ U, t i = s i

theorem match_weight (U : Finset (Fin N)) (s : Secret k) :
    (2:ℝ)^U.card * (𝔼 t : Secret k, flag (matchingOn k U s t)) = 1 := by
  let u : Centers k U.card := U.equivFin.symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ U))
  rw [← center_weight k u (s ∘ u)]
  apply congrArg ((2:ℝ)^U.card * ·)
  apply Finset.expect_congr rfl
  intro t _
  have he : matchingOn k U s t ↔ s ∘ u = t ∘ u := by
    constructor
    · intro h
      funext i
      exact (h (u i) (U.equivFin.symm i).property).symm
    intro h i hi'
    have ht := congrFun h (U.equivFin ⟨i,hi'⟩)
    simpa [u] using ht.symm
  by_cases h : matchingOn k U s t
  · simp [flag,h,he.mp h]
  simp [flag,h,mt he.mpr h]

noncomputable def exposedRows (R : Observation k) (s : Secret k) (X : System k) :=
  Finset.univ.filter (fun j ↦ exposed k R s j (X j).2)

noncomputable def requiredVertices (R : Observation k) (s : Secret k) (X : System k)
    (U : Finset (Fin N)) := U ∪ (exposedRows k R s X).image (fun j ↦ j.val.1)

theorem vertex_count (R : Observation k) (s : Secret k) (X : System k)
    (U : Finset (Fin N)) :
    (2:ℝ)^(requiredVertices k R s X U).card ≤ (2:ℝ)^U.card * vertexPrice k R s X := by
  have he : vertexPrice k R s X = (2:ℝ)^(exposedRows k R s X).card := by
    unfold vertexPrice vertexFactor exposedRows
    rw [← Finset.prod_filter,Finset.prod_const]
  rw [he,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

def allIncident (U : Finset (Fin N)) (X Y : System k) :=
  ∀ j : Edge k, j.val.1 ∈ U ∨ j.val.2 ∈ U → X j = Y j

theorem matched_rows (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (e : NoiseT) (A : Coefficients k) (U : Finset (Fin N))
    (t : Secret k) (ht : matchingOn k (requiredVertices k R s (equations k A s e) U) s t) :
    sameObservation k R (equations k A s e) (vertexRows k A s e t) ∧
    allIncident k U (equations k A s e) (vertexRows k A s e t) := by
  have hu : matchingOn k U s t := fun i hi' ↦ ht i (Finset.mem_union_left _ hi')
  refine ⟨⟨fun _ ↦ rfl,?_⟩,?_⟩
  · intro j
    rcases vertex_change k A s e t j with h|⟨hs,ha,_,he⟩
    · rw [h]
      exact hr.1 _ _
    rw [he]
    apply hidden_step k R hr s j _ hs
    intro hx
    exact ha (ht _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩)))
  intro j hj
  rcases vertex_change k A s e t j with h|⟨_,ha,hb,_⟩
  · exact h.symm
  exact (hj.elim (fun h ↦ ha (hu _ h)) (fun h ↦ hb (hu _ h))).elim

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
