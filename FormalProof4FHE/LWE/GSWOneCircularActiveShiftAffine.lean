import FormalProof4FHE.LWE.GSWOneCircularZeroLeavesSecurity

/-! # One mask translation on the full set of active positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

/-! ## Fix the secret outside all marked positions -/

section

variable {n l u : ℕ}
local notation "Selection" => Fin l ↪ Fin n

/-- Enumerate every marked position, including the possible empty set. -/
noncomputable def active (y : Bits l) : Fin (ones y).card ↪ Fin l :=
  ((ones y).equivFinOfCardEq rfl).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem selected (y : Bits l) (i : Fin (ones y).card) : y (active y i) = true :=
  (Finset.mem_filter.mp (((ones y).equivFinOfCardEq rfl).symm i).property).2

theorem included {y : Bits l} {i : Fin l} (h : y i = true) : i ∈ Set.range (active y) := by
  let j : ↥(ones y) := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  refine ⟨(ones y).equivFinOfCardEq rfl j,?_⟩
  change (((ones y).equivFinOfCardEq rfl).symm ((ones y).equivFinOfCardEq rfl j)).val = i
  rw [Equiv.symm_apply_apply]

noncomputable def fixed (e : Selection) (s : Bits n) :=
  assign e s (fun _ ↦ false)

theorem fixed_same (e : Selection) (s t : Bits n)
    (h : ∀ i ∉ Set.range e, s i = t i) : fixed e s = fixed e t := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    simp only [fixed,assign_at]
  simp only [fixed,assign_out _ _ _ _ hi,h i hi]

theorem reinsert (e : Selection) (s : Bits n) :
    assign e (fixed e s) (s ∘ e) = s := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [assign_at]
    rfl
  simp only [fixed,assign_out _ _ _ _ hi]

end

/-! ## One translation throughout each set of active keys -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "q" => modulus k
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)
local notation "Tickets" => Bits u

local notation "Coins" => Bits l

local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
def ConstantOn {α : Type} (L : Pool) (y : Coins) (f : Ks → α) :=
  ∀ s t, (∀ i ∉ Set.range ((active y).trans L), s i = t i) → f s = f t

def Realizes (L : Pool) (y : Coins) (V : Ks → Body) :=
  ∃ Z : Move, ConstantOn k L y Z ∧
    ∀ s, (Z s).2 - binaryEmbed s ᵥ* (Z s).1 = V s

noncomputable def offset (C : SecretCube.Chart N M u q) : Obs :=
  (-SecretCube.deposit C.slots (C.translate 0),C.center 0)

theorem chart_law (C : SecretCube.Chart N M u q) (x : Tickets) :
    (offset k C).2 - binaryEmbed (C.key x) ᵥ* (offset k C).1 = C.shift x := by
  simp only [offset,vecMul_neg,sub_neg_eq_add,SecretCube.effect,← C.law,vecMul_zero,zero_add]

theorem lift (L : Pool) (y : Coins) (V : Ks → Body)
    (hc : ∀ s, ∃ C : SecretCube.Chart N M (ones y).card q,
      C.key = assign ((active y).trans L) s ∧ C.shift = V ∘ C.key) :
    Realizes k L y V := by
  choose C hkey hval using hc
  let e := (active y).trans L
  refine ⟨fun s ↦ offset k (C (fixed e s)),fun s t h ↦ ?_,fun s ↦ ?_⟩
  · exact congrArg (fun v ↦ offset k (C v)) (fixed_same e s t h)
  have he : (C (fixed e s)).key (s ∘ e) = s := by
    rw [hkey]
    exact reinsert e s
  have ht := chart_law k (C (fixed e s)) (s ∘ e)
  rwa [hval,Function.comp_apply,he] at ht

theorem raw (L : Pool) (y : Coins) :
    Realizes k L y (fun s ↦ phase k L s (coins L y s)) := by
  apply lift
  intro s
  obtain ⟨C,hc,_,hv⟩ := MaskCoins.chart k L y s (active y) (selected y)
  exact ⟨C,hc,hv⟩

end

/-! ## The marker correction is affine within the same active set -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Marks" => Fin l ↪ Fin (count k)
open MaskCoins (single_of bit bits)
open ControlSlots (Single)

theorem exterior (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (y : Coins) :
    ConstantOn k L y (fun s ↦ s p) := by
  refine fun s t h ↦ h p ?_
  rintro ⟨i,rfl⟩
  exact hp ⟨active y i,rfl⟩

theorem corrected (L : Pool) (y : Coins) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) :
    Realizes k L y (fun s ↦ phase k L s (coins L y s) + correction k p J s (coins L y s)) := by
  apply lift
  intro s
  let a := active y
  let t := assign (a.trans L) s
  have ho : p ∉ Set.range (a.trans L) := by
    rintro ⟨i,rfl⟩
    exact hp ⟨a i,rfl⟩
  let v := fun x ↦ correction k p J (t x) (coins L y (t x))
  have hv (j) : Single (fun x ↦ v x j) := by
    by_cases hj : j ∈ Set.range J
    · obtain ⟨i,rfl⟩ := hj
      refine single_of (bit (a.trans L) s (L i)) (fun x r h ↦ ?_)
      simp only [v,t,MaskCoins.correction,MaskCoins.bits,assign_out _ _ _ _ ho,ite_apply,binaryEmbed,
        assign_at,coins_at,h]
    left
    intro x r
    simp only [v,t,MaskCoins.correction,MaskCoins.bits,assign_out _ _ _ _ ho,ite_apply,binaryEmbed,
      assign_out _ _ _ _ hj]
  obtain ⟨C,hc,_,he⟩ := MaskCoins.chart k L y s a (selected y)
  obtain ⟨C',hk,_,hx⟩ := MaskCoins.augment k C v hv
  refine ⟨C',hk.trans hc,?_⟩
  rw [hx,he,hk,hc]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
