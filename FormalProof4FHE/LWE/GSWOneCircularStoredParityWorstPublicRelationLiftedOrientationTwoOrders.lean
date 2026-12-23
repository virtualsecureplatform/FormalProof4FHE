import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationNearMixed

/-! # Both order estimates under the same ordinary binary LWE assumption -/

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

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem mixed_mono {n : ℕ} (m : ℕ) (u : List (Fin n)) (f : Equiv.Perm (Fin n) → ℝ)
    {b c : ℝ} (h : Mixed m u f b) (e : b ≤ c) : Mixed m u f c := by
  induction m generalizing u f with
  | zero => exact fun σ ↦ (h σ).trans e
  | succ m ih => exact fun i j hi hj hij ↦ ih _ _ (h i j hi hj hij)

theorem depth_mass (hl : Hard depth) (P : Polynomial ℕ) :
    ∃ a : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (a j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → massAbs (centered j O) ≤ a j := by
  obtain ⟨δ,hδ,hu⟩ := decision_uniform hl P 1
  refine ⟨_,scaled (size+1) hδ,?_⟩
  intro j O ho
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  refine (mass_bound j _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.expect_le Finset.univ_nonempty fun l _ ↦
    Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_
  let E := layout j (fun _ ↦ false)
  let J : Links (r := depth) j := fun _ ↦ none
  exact hu j O ho E _ (parity_partition j E J
    ⟨fun _ _ ↦ template l ∘ σ,fun _ ↦ ⟨0,by simp⟩,fun _ ↦ rfl⟩)

theorem two_orders (hl : Hard depth) (P Q : Polynomial ℕ) :
    ∃ (ε a : ℕ → ℝ) (l : ℕ → ℕ),
      negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧ negligible (fun j ↦ ENNReal.ofReal (a j)) ∧
      Tendsto l atTop atTop ∧
      (∀ j (O : ViewObserver j), Within P j O → ∀ m, 2^(depth j - m) ≤ Q.eval j →
        Mixed m [] (centered j O) (ε j)) ∧
      (∀ᶠ j in atTop, ∀ O : ViewObserver j, Within P j O →
        Mixed (l j + 1) [] (centered j O) (ε j) →
          ∀ σ, |centered j O σ|^2 ≤ a j) := by
  obtain ⟨δ,hd,hu⟩ := depth_mixed hl P Q
  obtain ⟨b,hb,hv⟩ := depth_mass hl P
  let ε := fun j ↦ max (δ j) 0
  have he : negligible (fun j ↦ ENNReal.ofReal (ε j)) := by
    simpa [ε,ENNReal.ofReal_max] using hd
  let a := fun j ↦ ε j + b j
  have ha : negligible (fun j ↦ ENNReal.ofReal (a j)) := negligible_ofReal_add he hb
  refine ⟨ε,a,reach a,he,ha,unbounded a ha,?_,?_⟩
  · exact fun j O hO m hm ↦ mixed_mono m [] _ (hu j O hO m hm) (le_max_left _ _)
  filter_upwards [reach_bound a ha] with j hj
  intro O ho hm σ
  exact square_bound j a (le_max_right _ _) hm (add_le_add le_rfl (hv j O ho)) hj σ

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
