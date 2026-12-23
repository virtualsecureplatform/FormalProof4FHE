import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationLayout

/-! # Binary LWE controls every fixed orientation replacement, even with adaptive pivots -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

noncomputable def links (z : Z) : Links (r := depth) k := fun j ↦
  Sum.elim (fun _ ↦ none)
    (fun i ↦ Sum.elim some (fun _ ↦ none) ((order k z).symm i)) ((rest k).symm j)

noncomputable def label (z : Z) (b : B) : Bits (N-d) :=
  Restriction.join (rest k) Bool (b,fun j ↦ z j ^^ orient k z b (fun _ ↦ false) j)

theorem lift_key (z : Z) (b : B) (a : A) :
    key k z b a = Restriction.join (layout k z) Bool
      (a,changeBits k (links k z) a (label k z b)) := by
  funext j
  obtain ⟨i,rfl⟩ := (sides k).surjective j
  rcases i with i|i <;> obtain ⟨u,rfl⟩ := (order k z).surjective i <;> cases u <;>
    simp [key,pack,orient,layout,changeBits,links,label,Restriction.join]

theorem decision (hl : Hard depth) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (D : ViewObserver j), Within P j D → ∀ z b t,
        (𝔼 a, difference j D (key j z b a) t) ≤ δ j := by
  obtain ⟨ε,he,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun j ↦ ε j + ε j,negligible_ofReal_add he he,?_⟩
  intro j D hD z b t
  let E := layout j z
  let J := links j z
  let y := label j z b
  have hs : ShiftBound j E D ((1 : Polynomial ℕ).eval j) (ε j) :=
    fun C ↦ hu j D hD E (fun _ ↦ outer j E C)
  simp_rw [lift_key]
  apply decision_slice j E D hs (fun a ↦ changeBits j J a y) (fun _ ↦ t)
  exact ⟨fun _ ↦ linear j E J y,fun _ ↦ bias j E y,fun _ ↦ t,fun _ ↦ ⟨0,by simp⟩,
    fun a ↦ ⟨parity_affine j E J y a,rfl⟩⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
