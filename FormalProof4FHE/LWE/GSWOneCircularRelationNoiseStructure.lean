import FormalProof4FHE.LWE.GSWOneCircularRelationNoiseSecurity

/-! # Symmetric pair changes with prescribed linear moments -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.RelationNoise

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open AffineRelations (group proxy fee terms)
open FreshLabels (Kernel)
open FreshEntropy (reserve)
open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)

/-! ## The symmetric quadratic changes annihilate every fixed linear moment -/

section

open Finsupp (linearCombination)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow product signal_product at_level at_public)
open AffineRelations (point IsRelation weighted_point weighted sum_terms)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "emb" => binaryEmbed (R := ZMod (modulus k))

noncomputable def coefficient {C : Set Ks} (z : C →₀ ℤ) (i j : Pos) : Q :=
  ∑ a ∈ z.support, (z a : Q) * emb a.val i * emb a.val j

theorem coordinate (s : Ks) (i : Pos) :
    point (terms s) (some i) = (if s i then 1 else 0 : ℤ) := by
  simp [point,terms,Finset.sum_apply,Pi.single_apply]

variable {C : Set (Bits (dimension k))} {z : C →₀ ℤ}

theorem first (hz : IsRelation (fun a : C ↦ terms a.val) z) (i : Pos) :
    (∑ a ∈ z.support, (z a : Q) * emb a.val i) = 0 := by
  unfold IsRelation at hz
  have hh := congrFun hz (some i)
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    Pi.zero_apply,coordinate] at hh
  have ht := congrArg (fun x : ℤ ↦ (x : Q)) hh
  simpa [binaryEmbed,zsmul_eq_mul,apply_ite] using ht

theorem symmetric (z : C →₀ ℤ) (i j : Pos) :
    coefficient k z i j = coefficient k z j i :=
  Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

theorem diagonal (hz : IsRelation (fun a : C ↦ terms a.val) z) (i : Pos) :
    coefficient k z i i = 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (first k hz i)
  intro a _
  cases h : a.val i <;> simp [binaryEmbed,h]

theorem moment (hz : IsRelation (fun a : C ↦ terms a.val) z)
    (u : Vec) (c : Q) (h : ∀ s ∈ C, emb s ⬝ᵥ u = c) (i : Pos) :
    coefficient k z i ⬝ᵥ u = 0 := by
  simp only [coefficient,dotProduct,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ a ∈ z.support, (z a : Q) * (emb a.val i * (emb a.val ⬝ᵥ u)) = 0
  simp only [fun a : C ↦ h _ a.property,← mul_assoc,← Finset.sum_mul,first k hz i,zero_mul]

end

end

/-! ## Which entries move at each gadget level -/

section

open Finsupp (linearCombination)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow product signal_product at_level at_public)
open AffineRelations (point IsRelation weighted_point weighted sum_terms)

open StoredParity.Circuit.Correction.Worst.PublicRelation

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "H" C:arg => group k C (StoredParity.signal (native k) (publicSamples k))
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "emb" => binaryEmbed (R := ZMod (modulus k))

theorem direct (s : Ks) (i : Pos) (d : Dig) :
    sig s (levelRow k (i,0) d) = (2:Q)^d.val * emb s i := by
  rw [← signal_product,at_level]
  cases h : s i <;> simp [product,Lifted.factor,binaryEmbed,h]

theorem pair (s : Ks) (i j : Pos) (d : Dig) :
    sig s (levelRow k (i,j.succ) d) = -((2:Q)^d.val) * (emb s i * emb s j) := by
  rw [← signal_product,at_level]
  cases h : s i <;> cases g : s j <;> simp [product,Lifted.factor,binaryEmbed,h,g]

theorem public_value (s : Ks) (j : Fin Pub) :
    sig s (publicColumn (native k) (n := N) (p := Pub) j) = 0 := by
  rw [← signal_product,at_public]

theorem value {C : Set Ks} (z : C →₀ ℤ) (t : Cols) :
    (linearCombination ℤ (fun a : C ↦ sig a.val) z : Y) t =
      ∑ a ∈ z.support, (z a : Q) * sig a.val t := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul]

theorem shape {C : Set Ks} {v : Y} (hv : v ∈ H C) :
    ∃ z : C →₀ ℤ, IsRelation (fun a : C ↦ terms a.val) z ∧
      (∀ j : Fin Pub, v (publicColumn (native k) (n := N) (p := Pub) j) = 0) ∧
      (∀ i d, v (levelRow k (i,0) d) = 0) ∧
      ∀ i j d, v (levelRow k (i,Fin.succ j) d) = -((2:Q)^d.val) * coefficient k z i j := by
  obtain ⟨z,hz,rfl⟩ := AffineRelations.mem_shifts.mp hv
  refine ⟨z,hz,?_,?_,?_⟩
  · intro j
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
      public_value,smul_zero,Finset.sum_const_zero]
  · intro i d
    refine (value k z (levelRow k (i,0) d)).trans ?_
    rw [← mul_zero ((2:Q)^d.val),← first k hz i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [direct,mul_left_comm]
  intro i j d
  refine (value k z (levelRow k (i,j.succ) d)).trans ?_
  rw [coefficient,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [pair,mul_left_comm,mul_assoc (z a : Q)]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.RelationNoise
