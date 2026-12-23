import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPairGraph

/-! # Sharp bounds for affine agreement on selected GSW pair columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open scoped Classical

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction

variable (k : ℕ)
local notation "g" => native k
local notation "PP" => publicSamples k

variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "L" => HalfAt r k

local notation "aff" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase
local notation "unitCol" => Orbit.pivot e (native k) (publicSamples k) (Orbit.levels k)

variable (G : Fin (r k) → Fin (r k) → Prop)

def agreesOn (t : L) (s : Bits (r k)) : Prop :=
  ∀ (i j : Fin (r k)) (h : i ≠ j), G i j →
    (internal k e s).2 (unitCol (Triangle.slot i j h)) =
      aff g PP t s (unitCol (Triangle.slot i j h))

noncomputable def graphMatches (t : L) := Finset.univ.filter (agreesOn k e G t)

theorem graph_bound (t : L) : (graphMatches k e G t).card ≤ (freeSets G).card := by
  apply graph_card _ G (q := modulus k)
    (show 1 < modulus k by unfold modulus; exact one_lt_pow₀ (by decide) (by unfold scale; positivity))
  intro i j h hij
  apply pair_form k e _ t i j h
  exact fun s hs ↦ (Finset.mem_filter.mp hs).2 i j h hij

theorem zero_optimal : (graphMatches k e G 0).card = (freeSets G).card := by
  refine le_antisymm (graph_bound k e G 0) ?_
  let enc : Finset (Fin (r k)) → Bits (r k) := fun U i ↦ decide (i ∈ U)
  apply Finset.card_le_card_of_injOn enc
  · intro U hU
    have hf := (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i j h hij
    rw [unit_entry]
    have hz : i ∉ U ∨ j ∉ U := by
      by_cases hi : i ∈ U
      · exact Or.inr fun hj ↦ hf i hi j hj h hij
      exact Or.inl hi
    rcases hz with hi|hj
    · simp [enc,binaryEmbed,hi,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase]
    · simp [enc,binaryEmbed,hj,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase]
  intro U _ V _ he
  ext i
  simpa [enc] using congrFun he i

noncomputable def graphMenu {m : ℕ}
    (H : Fin m → Fin (r k) → Fin (r k) → Prop) (t : Fin m → L) :=
  Finset.univ.biUnion (fun i ↦ graphMatches k e (H i) (t i))

theorem graphMenu_bound {m : ℕ}
    (H : Fin m → Fin (r k) → Fin (r k) → Prop) (t : Fin m → L) :
    (graphMenu k e H t).card ≤ ∑ i, (freeSets (H i)).card :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ graph_bound k e (H i) (t i))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
