import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationNative

/-! # Independent relabellings of the key and of its encrypted coordinates -/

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

def changeKey (π : Perm) : Equiv.Perm (Secret k) :=
  ⟨fun s ↦ s ∘ π,fun s ↦ s ∘ π.symm,by intro s; funext i; simp,
    by intro s; funext i; simp⟩

theorem ordered_eq (σ : Perm) : ordered k D σ = 𝔼 s, observe k D s (s ∘ σ) := by
  simp only [ordered,accepted,observe_mark]

theorem order_action (π ρ σ : Perm) :
    ordered k (D ∘ rewire k π ρ) σ = ordered k D (π⁻¹ * σ * ρ) := by
  rw [ordered_eq,ordered_eq]
  refine Fintype.expect_equiv (changeKey k π) _ _ fun s ↦ ?_
  rw [law]
  have ht : (changeKey k π s) ∘ ⇑(π⁻¹ * σ * ρ) = (s ∘ σ) ∘ ρ := by
    funext i
    simp [changeKey]
  rw [ht]
  rfl

theorem zero_action (π ρ : Perm) :
    Extrapolate.score (zero g N pp (fresh k)) (D ∘ rewire k π ρ) =
    Extrapolate.score (zero g N pp (fresh k)) D := by
  simp only [zero_score,← observe_blank]
  refine Fintype.expect_equiv (changeKey k π) _ _ fun s ↦ ?_
  rw [law]
  rfl

theorem within_action (π ρ : Perm) (P : Polynomial ℕ) (hd : Within P k D) :
    Within P k (D ∘ rewire k π ρ) := by
  obtain ⟨I,inst,c,f,hc,ht,hb,he⟩ := hd
  refine ⟨I,inst,c,fun i ↦ f i ∘ rewire k π ρ,hc,ht,?_,fun v ↦ he _⟩
  intro i
  have h := Builds.series (.wires (free_wiring k π ρ)) ((hb i).subst (rewire k π ρ))
  simp only [pull, Set.image_singleton,zero_add] at h
  exact h

def firstIndex : Fin (dimension k) := ⟨0,by have := dimension_ge k; omega⟩
def secondIndex : Fin (dimension k) := ⟨1,by have := dimension_ge k; omega⟩
noncomputable def exchange := Equiv.swap (firstIndex k) (secondIndex k)

noncomputable def pairGap := |ordered k D 1 - ordered k D (exchange k)|

theorem conjugate (i j : Fin N) (h : i ≠ j) :
    ∃ π : Perm, π⁻¹ * exchange k * π = Equiv.swap i j := by
  let η := Equiv.swap i (firstIndex k)
  let π : Perm := Equiv.swap (η j) (secondIndex k) * η
  have hi : η i = firstIndex k := Equiv.swap_apply_left _ _
  have hj : firstIndex k ≠ η j := hi ▸ η.injective.ne h
  have hne : firstIndex k ≠ secondIndex k := by
    intro e
    have := congrArg Fin.val e
    simp [firstIndex,secondIndex] at this
  have h₁ : π i = firstIndex k := by
    simp only [π,Equiv.Perm.mul_apply,hi,Equiv.swap_apply_of_ne_of_ne hj hne]
  have h₂ : π j = secondIndex k := Equiv.swap_apply_left _ _
  refine ⟨π,?_⟩
  apply Equiv.ext
  intro x
  apply π.injective
  simp only [Equiv.Perm.mul_apply,exchange,← h₁,← h₂]
  by_cases a : x = i
  · simp [a]
  by_cases b : x = j
  · simp [b]
  rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne a) (π.injective.ne b),
    Equiv.swap_apply_of_ne_of_ne a b]
  simp

theorem step_bound (i j : Fin N) (σ : Perm) :
    ∃ π ρ : Perm, |ordered k D (Equiv.swap i j * σ) - ordered k D σ| ≤
      pairGap k (D ∘ rewire k π ρ) := by
  by_cases h : i = j
  · refine ⟨1,1,?_⟩
    have e : Equiv.swap i j = (1 : Perm) := by rw [h,Equiv.swap_self]; rfl
    rw [e,one_mul,sub_self,abs_zero]
    exact abs_nonneg _
  obtain ⟨π,hπ⟩ := conjugate k i j h
  refine ⟨π,π * σ,le_of_eq ?_⟩
  rw [pairGap,order_action,order_action,mul_one,inv_mul_cancel_left,← mul_assoc,hπ,
    abs_sub_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
