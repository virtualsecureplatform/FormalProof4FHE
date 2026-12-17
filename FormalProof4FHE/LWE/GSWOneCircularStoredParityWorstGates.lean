import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstCover

/-! # Gate bounds for the list of retargeted circuits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

open IntervalCover.Circuit.Gates (gatePoly gate_eval flipCost gates)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (bundle)

def Fits (a : ℕ) : Prop := ∀ i, Builds (wires k) {fun v ↦ f v i} a

variable (P : Polynomial ℕ)

theorem retarget_size (hf : Fits k f (P.eval k)) :
    Fits k (retarget k f b) ((gatePoly 0 P + 1).eval k) := by
  let H := fun x : Batch k ↦ save (transformTranscript φ ω b x)
  have hg : Builds (batch (modulus k) N M (width k)) (pull H (wires k))
      ((N+1)*M*width k*flipCost N (width k)) := by
    have h := bundle (IntervalCover.Circuit.Gates.flip
      (show modulus k = 2^width k by unfold modulus; rfl) φ ω b)
    unfold wires stored pull H
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
    exact h
  intro i
  have hs := (hf i).subst H
  unfold pull at hs
  rw [Set.image_singleton] at hs
  have ha := (hg.series hs).subst read
  unfold pull at ha
  rw [Set.image_singleton] at ha
  have he := combine ha (Builds.constant _ (b i)) MultiKeyAffine.maskedBit
  rw [Polynomial.eval_add,Polynomial.eval_one,gate_eval]
  apply he.budget
  unfold gates
  omega

noncomputable def batchLength (p : Polynomial ℕ) := p * (size + 1)

theorem length_eq : (batchLength P).eval k = P.eval k * (N+1) := by
  rw [batchLength,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]

theorem menu (hf : Fits k f (P.eval k)) (p : Polynomial ℕ) (hp : 0 < p.eval k) :
    ∃ g : Fin ((batchLength p).eval k) → Guess k,
      (∀ i, Fits k (g i) ((gatePoly 0 P + 1).eval k)) ∧
      ∀ t, ∃ i, wins k f ≤ score k (g i) t + loss k + ((p.eval k:ℕ):ℝ)⁻¹ := by
  rw [length_eq]
  obtain ⟨v,hv⟩ := cover k f _ hp
  exact ⟨fun i ↦ retarget k f (v i),fun i ↦ retarget_size k f _ _ hf,hv⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
