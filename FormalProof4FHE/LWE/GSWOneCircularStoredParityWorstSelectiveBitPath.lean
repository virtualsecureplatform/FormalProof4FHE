import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveRotateBound

/-! # A path of single residual-secret bit changes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



local notation "M" => count k
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)
variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)



local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "Z" => matrixErrorSampler N M (narrow k)


open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (transformTranscript flip)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

theorem flip_average (s : Secret k) (q : Secret k → ℝ) :
    (expectation blind fun b ↦ q (flip b s)) = expectation blind q := by
  have he (b : Secret k) : flip b s = flip s b := by
    funext j
    simp only [GSWBinaryRandomization.flip]
    cases s j <;> cases b j <;> rfl
  simp_rw [he]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  let e : Equiv.Perm (Secret k) := ⟨flip s,flip s,inverse_flip k s,inverse_flip k s⟩
  exact congrArg (fun a : ℝ ↦ a / Fintype.card (Secret k))
    (Fintype.sum_equiv e _ _ (fun _ ↦ rfl))

theorem separate_flip :
    separate k I f tag P out =
      expectation blind fun b ↦ experiment k I f tag P out (flip b) (verifyRate k) := by
  unfold separate experiment verifyRate
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext H
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext E
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext x
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext A
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext e
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext C
  conv_lhs => rw [swap blind]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext s
  symm
  exact flip_average k s (fun t ↦ if binaryEmbed
    (attempt k I f tag P out (fun _ ↦ t) H E x A e s C) ᵥ* C = binaryEmbed s ᵥ* C
    then (1:ℝ) else 0)

def switchBit (i : Fin N) (s : Secret k) : Secret k :=
  fun j ↦ if j = i then !s j else s j

def prefixFlip (b : Secret k) (t : ℕ) : Secret k :=
  fun j ↦ if j.val < t then b j else false

theorem step_path (b : Secret k) (t : ℕ) (ht : t < N) :
    flip (prefixFlip k b (t+1)) =
      if b ⟨t,ht⟩ then flip (prefixFlip k b t) ∘ switchBit k ⟨t,ht⟩
      else flip (prefixFlip k b t) := by
  funext s j
  by_cases h : j = ⟨t,ht⟩
  · subst j
    cases hb : b ⟨t,ht⟩ <;> simp [hb,GSWBinaryRandomization.flip,
      prefixFlip,switchBit,MultiKeyAffine.maskedBit]
  have hn : j.val ≠ t := fun he ↦ h (Fin.ext he)
  have he : j.val < t+1 ↔ j.val < t := by omega
  cases hb : b ⟨t,ht⟩ <;> simp [GSWBinaryRandomization.flip,
    prefixFlip,switchBit,he,h]

noncomputable def bitDrop (i : Fin N) :=
  linked k I f tag P out - experiment k I f tag P out (switchBit k i) (verifyRate k)


theorem path_bound (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) (d : ℝ)
    (hd : 0 ≤ d) (h : ∀ b i, bitDrop k I (rotateResidual k I f b) tag P out i ≤ d) :
    linked k I f tag P out ≤ separate k I f tag P out + (N:ℝ)*(d+2*rotationLoss k B) := by
  let p := fun r ↦ experiment k I f tag P out r (verifyRate k)
  have hp : 0 ≤ rotationLoss k B :=
    (abs_nonneg _).trans (rotate_verify k I f tag P out B hf (fun _ ↦ false) id)
  have hu (b : Secret k) (t : ℕ) (ht : t ≤ N) :
      p id ≤ p (flip (prefixFlip k b t)) + (t:ℝ)*(d+2*rotationLoss k B) := by
    induction t with
    | zero =>
      have hz : flip (prefixFlip k b 0) = id := by
        funext s j
        simp [prefixFlip,GSWBinaryRandomization.flip,MultiKeyAffine.maskedBit]
      simp [hz]
    | succ t ih =>
      have ht' : t < N := ht
      have prev := ih (by omega)
      rw [step_path k b t ht',Nat.cast_succ]
      split
      · let a := prefixFlip k b t
        have h1 := (abs_le.mp (rotate_verify k I f tag P out B hf a id)).2
        have h2 := (abs_le.mp (rotate_verify k I f tag P out B hf a (switchBit k ⟨t,ht'⟩))).1
        have hh := h a ⟨t,ht'⟩
        unfold bitDrop linked at hh
        rw [Function.comp_id] at h1
        unfold p at *
        unfold a at h1 h2 hh
        linarith only [prev,h1,h2,hh]
      linarith only [prev,hd,hp]
  rw [separate_flip]
  conv_lhs => rw [← expectation_const blind (linked k I f tag P out)]
  conv_rhs => rhs; rw [← expectation_const blind ((N:ℝ)*(d+2*rotationLoss k B))]
  rw [← expectation_add]
  apply Span.mono_E
  intro b
  have hb : prefixFlip k b N = b := funext fun j ↦ ite_eq_left j.isLt
  have hx := hu b N le_rfl
  rw [hb] at hx
  exact hx


open IntervalCover.Circuit.Gates (gatePoly)
theorem bit_worst (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    ∃ (g : Guess k) (i : Fin N), Fits k g ((gatePoly 0 B + 1).eval k) ∧
      linked k I f tag P out ≤ separate k I f tag P out +
        (N:ℝ)*(max 0 (bitDrop k I g tag P out i)+2*rotationLoss k B) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,(show 0 < depth k by unfold depth scale; positivity).trans_le (depth_le k)⟩⟩
  obtain ⟨⟨b,i⟩,_,hh⟩ := Finset.exists_max_image Finset.univ
    (fun x : Secret k × Fin N ↦ bitDrop k I (rotateResidual k I f x.1) tag P out x.2)
    Finset.univ_nonempty
  exact ⟨_,i,rotate_size k I f b B hf,path_bound k I f tag P out B hf _ (le_max_left _ _)
    (fun a j ↦ (hh (a,j) (Finset.mem_univ _)).trans (le_max_right _ _))⟩

theorem verify_nonneg (r : Secret k → Secret k) :
    0 ≤ experiment k I f tag P out r (verifyRate k) := by
  unfold experiment verifyRate
  repeat' (apply nonneg_mean; intro)
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
