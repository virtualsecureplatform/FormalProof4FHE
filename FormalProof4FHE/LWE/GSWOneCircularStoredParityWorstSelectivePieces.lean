import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveSecurity
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdjust

/-! # Charging for pieces of an affine representation of selected signals -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open scoped Classical
open Correction.Affine.Rigidity.Public (swap)

variable {T : Type} [Fintype T] (read : Batch k → T) {r : ℕ} (W : T → Plan k r)
    (g : T → Secret k) (hp : partialRead k I read W)
    (hg : ∀ X, f (storeTranscript (native k) (n := dimension k) (p := publicSamples k) X) = g (read X))
    {U : Type} [Fintype U] (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j)

local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)


def slope (s : Secret k) : AType := mix k I (P (tag s)) 0

theorem subtract_mask (A B L : AType) :
    mix k I A B - mix k I L 0 = mix k I (A-L) B := by
  ext i j
  cases h : I j <;> simp [mix,h]

include hp hg ht in
theorem piece_fixed (H : HType) (C : CType) (E : AType) (e : Body k) :
    (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ AType)
      fun B ↦ hit k I (adjust k f (slope k I tag P) s) H C E B s e) ≤
      (Fintype.card (V × U) : ℝ) * limit k r := by
  let a := fun s ↦ e + signal (native k) (publicSamples k) s
  let c := fun s ↦ (binaryEmbed s ᵥ* C,tag s)
  let d := fun u : V × U ↦ (u.1 ᵥ* H) + (e + out u.2)
  let A := fun u : V × U ↦ C*H+E - P u.2
  refine le_trans ?_ (tagged_masks k I read W hp a (fun s ↦ d (c s)) g A c d
    (fun _ _ _ ↦ rfl))
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro B
  have he : joinBody k I ((binaryEmbed s ᵥ* C) ᵥ* H) (binaryEmbed s ᵥ* B) +
      e + signal (native k) (publicSamples k) s - binaryEmbed s ᵥ* slope k I tag P s =
      joinBody k I (d (c s)) (binaryEmbed s ᵥ* B + a s) := by
    rw [slope,vec_mix,vecMul_zero]
    funext j
    cases hj : I j
    · simp [a,joinBody,hj,add_assoc]
    simp only [joinBody,hj,ite_true,Pi.add_apply,Pi.sub_apply,d,c,ht s j hj]
    abel
  rw [hit,adjust_save,he,slope,subtract_mask,hg]
  exact le_rfl

include hp hg ht in
theorem piece_bound : adjustedRate k I f (slope k I tag P) ≤ ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r) := by
  unfold adjustedRate indexedGame
  simp only [Correction.Affine.Lossy.check]
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r)]
  apply Span.mono_E
  intro H
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const ($ᵗ CType) ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r)]
  apply Span.mono_E
  intro C
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const Z ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r)]
  apply Span.mono_E
  intro E
  simp only [PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,
    ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff]
  change (expectation ($ᵗ AType) fun B ↦ expectation ($ᵗ Secret k) fun s ↦
    expectation err (hit k I (adjust k f (slope k I tag P) s) H C E B s)) ≤ _
  rw [swap]
  simp_rw [swap ($ᵗ AType) err]
  rw [swap]
  conv_rhs => rw [← expectation_const err ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r)]
  exact Span.mono_E _ fun e ↦ piece_fixed k I f read W g hp hg tag P out ht H C E e

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
