import FormalProof4FHE.LWE.GSWOneCircularAffineRelationsLifting

/-! # Secret-dependent shifts that preserve additive measurements -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AffineRelations

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

/-! ## Measurements preserved by every generated shift -/

section

open Finsupp (linearCombination)
variable {A I U V : Type} [AddCommGroup U] [AddCommGroup V]

theorem conservation (T : A → Finset I) (y : A → U)
    (K : U →+ V) (L : (I → ℤ) →+ V) (h : ∀ a, K (y a) = L (point (T a)))
    {v : U} (hv : v ∈ shifts T y) : K v = 0 := by
  obtain ⟨z,hz,rfl⟩ := mem_shifts.mp hv
  have hh := congrArg L (show linearCombination ℤ (fun a ↦ point (T a)) z = 0 from hz)
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,h,map_zero] using hh

variable [Fintype I]

noncomputable def weighted (d : I → V) : (I → ℤ) →+ V where
  toFun x := ∑ i, x i • d i
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

theorem weighted_point (d : I → V) (T : Finset I) :
    weighted d (point T) = ∑ i ∈ T, d i := by
  rw [point,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [weighted,Pi.single_apply,ite_smul]

theorem same (T : A → Finset I) (y : A → U)
    (K : U →+ V) (d : I → V) (h : ∀ a, K (y a) = ∑ i ∈ T a, d i)
    {v : U} (hv : v ∈ shifts T y) : K v = 0 :=
  conservation T y K (weighted d) (fun a ↦ (h a).trans (weighted_point _ _).symm) hv

end

section

variable {n m q : ℕ}

noncomputable def terms (s : Bits n) : Finset (Option (Fin n)) :=
  insert none ((Finset.univ.filter (fun i ↦ s i = true)).image some)

theorem sum_terms {V : Type} [AddCommMonoid V] (s : Bits n) (d : Option (Fin n) → V) :
    (∑ i ∈ terms s, d i) = (∑ i, if s i then d (some i) else 0) + d none := by
  rw [terms,Finset.sum_insert (by simp),Finset.sum_image (Option.some_injective _).injOn,
    Finset.sum_filter,add_comm]

theorem affine (s : Bits n) (d : Option (Fin n) → Fin m → ZMod q) :
    (∑ i ∈ terms s, d i) = binaryEmbed s ᵥ* Matrix.of (fun i ↦ d (some i)) + d none := by
  rw [sum_terms]
  refine congrArg (· + d none) ?_
  funext j
  rw [Finset.sum_apply,vecMul,dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by cases h : s i <;> simp [binaryEmbed,h]

end

/-! ## Approximating a fresh body shift on any supported set of secrets -/

section

open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open NativeHints (body_formula trial translate_body)
open LatticeCrypto (centeredRepr)

noncomputable def fee (i : ℕ) : ℝ :=
  Reduction.loss (count i) (wideRadius i) (retries i) (dimension i + 1)

theorem small : negligible (fun i ↦ ENNReal.ofReal (fee i)) := by
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible (fun i ↦ dimension i + 1) size
  intro i
  rw [size_eq]
  exact Nat.le_mul_of_pos_right _ (by unfold GSWOneCircular.weight; positivity)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => observeBody k

local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

noncomputable def group (C : Set Ks) (y : Ks → Y) : Submodule ℤ Y :=
  shifts (fun a : C ↦ terms a.val) (fun a ↦ y a.val)

theorem stable (D : offer) (s : Ks) (u v : Y)
    (h : ∀ j, (centeredRepr ((u-v) j)).natAbs ≤ N+1) :
    |adj D s u - adj D s v| ≤ fee k := by
  rw [body_formula,body_formula]
  refine PlantedMasks.uniform_bound fun A ↦ ?_
  have ht := flood (wideRadius k) (retries k) (N+1) (binaryEmbed s ᵥ* A + v) (u-v) h
    (fun b ↦ D (save (A,b)))
  rw [add_assoc,add_sub_cancel] at ht
  unfold trial
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans ht

theorem represent (C : Set Ks) (y : Ks → Y) :
    ∃ (A : Mask) (b : Y), ∀ s ∈ C, ∃ v ∈ group k C y, ∀ j,
      (centeredRepr ((y s + v - (binaryEmbed s ᵥ* A + b)) j)).natAbs ≤ N+1 := by
  obtain ⟨B,hB⟩ := residue (fun a : C ↦ terms a.val) (fun a ↦ y a.val)
  refine ⟨Matrix.of fun i ↦ B (some i),B none,fun s hs ↦ ?_⟩
  obtain ⟨v,hv,h⟩ := hB ⟨s,hs⟩
  refine ⟨v,hv,?_⟩
  simpa only [Fintype.card_option,Fintype.card_fin,affine] using h

/-- The choice of shift precedes the masks and noise. The same shift
works for all tests and all additional fixed response translations. -/
theorem proxy (C : Set Ks) (y : Ks → Y) :
    ∃ (A : Mask) (b : Y), ∀ s ∈ C, ∃ v ∈ group k C y, ∀ (D : offer) (w : Y),
      |adj D s (y s + v + w) - score (translated k s (-A,b+w)) D| ≤ fee k := by
  obtain ⟨A,b,h⟩ := represent k C y
  refine ⟨A,b,fun s hs ↦ ?_⟩
  obtain ⟨v,hv,hv'⟩ := h s hs
  refine ⟨v,hv,fun D w ↦ ?_⟩
  rw [← translate_body,← add_assoc (binaryEmbed s ᵥ* A)]
  apply stable
  rwa [add_sub_add_right_eq_sub]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineRelations
