import FormalProof4FHE.LWE.GSWOneCircularGridMomentsLeading

/-! # Upper-level relations in the fresh GSW game -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.UpperClass

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)

/-! ## Removing low-level pair coefficients inside a secret class -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))

noncomputable def phase (s : Ks) : Y := body k allBits s + upperPart k allBits s

def keep (t : Cols) : Prop :=
  match address k t with
  | none => True
  | some a => a.1 = a.2.1 ∨ cutoff k ≤ a.2.2.val

theorem phase_at (s : Ks) (t : Cols) :
    phase k s t = if keep k t then sig s t else 0 := by
  refine NativeCarry.each k (P := fun c ↦ body k allBits s c + upperPart k allBits s c =
    if keep k c then sig s c else 0) ?_ ?_ t
  · intro c
    simp only [NativeHints.public_eq,NativeHints.upper_public,add_zero,
      keep,NativeHints.address_public,ite_true]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero =>
    have hh : ¬NativeHints.internal k allBits (i,0) := by simp [NativeHints.internal]
    simp only [NativeHints.level_eq k _ _ _ _ hh,
      NativeHints.upper_elsewhere k _ _ _ _ hh,add_zero,keep,NativeHints.address_body,ite_true]
  | succ j =>
    by_cases he : i = j
    · subst j
      have hh : ¬NativeHints.internal k allBits (i,i.succ) := by simp [NativeHints.internal]
      simp only [NativeHints.level_eq k _ _ _ _ hh,
        NativeHints.upper_elsewhere k _ _ _ _ hh,add_zero,keep,NativeHints.address_pair,
        true_or,ite_true]
    have hh : NativeHints.internal k allBits (i,j.succ) := by simp [NativeHints.internal,he]
    simp only [NativeHints.level_zero k _ _ _ _ hh,zero_add,keep,
      NativeHints.address_pair,he,false_or,
      NativeHints.upper_pair k allBits s i j b (Finset.mem_univ _) (Finset.mem_univ _) he,
      RelationNoise.pair]
    cases hs : s i <;> cases ht : s j <;> simp [binaryEmbed,hs,ht]

theorem group_map (C : Set Ks) {v : Y} (hv : v ∈ group k C (phase k)) :
    ∃ u ∈ group k C sig, ∀ t, v t = if keep k t then u t else 0 := by
  obtain ⟨z,hz,rfl⟩ := AffineRelations.mem_shifts.mp hv
  refine ⟨_,AffineRelations.mem_shifts.mpr ⟨z,hz,rfl⟩,fun t ↦ ?_⟩
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,phase_at]
  by_cases h : keep k t <;> simp [h]

end

/-! ## Pair relations with the low levels fixed -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))

theorem shape {C : Set Ks} {v : Y} (hv : v ∈ group k C (phase k)) :
    ∃ z : C →₀ ℤ, IsRelation (fun a : C ↦ terms a.val) z ∧
      (∀ j : Fin Pub, v (publicColumn (native k) (n := N) (p := Pub) j) = 0) ∧
      (∀ i d, v (levelRow k (i,0) d) = 0) ∧
      ∀ (i j : Pos) (b : Dig), v (levelRow k (i,j.succ) b) =
        if relevant k allBits (i,j,b) then -((2:Q)^b.val) * coefficient k z i j else 0 := by
  obtain ⟨u,hu,he⟩ := group_map k C hv
  obtain ⟨z,hz,hp,hd,h⟩ := RelationNoise.shape k hu
  refine ⟨z,hz,fun j ↦ (he _).trans ?_,fun i d ↦ (he _).trans ?_,fun i j b ↦ (he _).trans ?_⟩
  · erw [hp j,ite_self]
  · erw [hd i d,ite_self]
  erw [h i j b]
  by_cases hij : i = j
  · subst j
    simp [relevant,RelationNoise.diagonal k hz]
  simp [keep,NativeHints.address_pair,relevant,hij]

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperClass
