import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationRectangle

/-! # A simultaneous transposition in the encryption key and encrypted string -/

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

noncomputable def left (z : Z) (i : Fin d) := sides k (inl (chosen k z i))
noncomputable def right (z : Z) (i : Fin d) := sides k (inr (chosen k z i))

noncomputable def transposePair (z : Z) (i : Fin d) :=
  Equiv.swap (left k z i) (right k z i)

theorem at_pair (z : Z) (hz : ready k z) (b : B) (a : A) (i : Fin d) :
    key k z b a (left k z i) = a i ∧ key k z b a (right k z i) = !(a i) := by
  have hh : orient k z b a (chosen k z i) = a i := by
    rw [← order_left]
    simp [orient,Restriction.join]
  simp [key,pack,left,right,Restriction.join,hh,opposite k z hz]

theorem key_toggle (z : Z) (hz : ready k z) (b : B) (a : A) (i : Fin d) :
    key k z b (toggle i a) = key k z b a ∘ transposePair k z i := by
  funext j
  by_cases hl : j = left k z i
  · subst j
    rw [Function.comp_apply,transposePair,Equiv.swap_apply_left,
      (at_pair k z hz b a i).2,(at_pair k z hz b (toggle i a) i).1]
    simp [toggle]
  by_cases hr : j = right k z i
  · subst j
    rw [Function.comp_apply,transposePair,Equiv.swap_apply_right,
      (at_pair k z hz b a i).1,(at_pair k z hz b (toggle i a) i).2]
    simp [toggle]
  rw [Function.comp_apply,transposePair,Equiv.swap_apply_of_ne_of_ne hl hr]
  have ho (l : Fin (H)) (h : l ≠ chosen k z i) :
      orient k z b (toggle i a) l = orient k z b a l := by
    obtain ⟨u,rfl⟩ := (order k z).surjective l
    rw [← order_left] at h
    cases u with
    | inr t => simp [orient,Restriction.join]
    | inl t =>
      have hn : t ≠ i := fun he ↦ h (by rw [he])
      simp [orient,Restriction.join,toggle,hn]
  obtain ⟨u,rfl⟩ := (sides k).surjective j
  cases u with
  | inl t =>
    have hn : t ≠ chosen k z i := fun he ↦ hl (by rw [he]; rfl)
    simp [key,pack,Restriction.join,ho t hn]
  | inr t =>
    have hn : t ≠ chosen k z i := fun he ↦ hr (by rw [he]; rfl)
    simp [key,pack,Restriction.join,ho t hn]

noncomputable def tableAt (D : ViewObserver k) (z : Z) (b : B) (a c : A) :=
  observe k D (key k z b a) (key k z b c)

theorem local_eq (D : ViewObserver k) (z : Z) (hz : ready k z) (b : B) (a c : A) (i : Fin d) :
    let s := key k z b a
    let t := key k z b c
    let τ := transposePair k z i
    rectangle (tableAt k D z b) i a c =
      observe k D s t - observe k D s (t ∘ τ) -
      observe k D (s ∘ τ) t + observe k D (s ∘ τ) (t ∘ τ) := by
  simp only [rectangle,tableAt,key_toggle k z hz]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
