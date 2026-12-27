import FormalProof4FHE.LWE.GSWOneCircularSparseFlipTransport

/-! # A polynomial circuit for the randomized change of secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SparseFlip

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)


open GSWBinaryRandomization (transformTranscript)
open IntervalCover.Circuit.Gates.Decode (unpack)
open HiddenPositions (Choices reachNear Enough)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst (loss inverse_flip)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "W" => width k

local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n:=N)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates (flipCost)

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let f := v + size*(v+u+v+u) + u + u
  (size+1)*rowPolynomial*w*f + P

theorem budget_eval (P : Polynomial ℕ) :
    (budget P).eval k = (N+1)*count k*W*flipCost N W + P.eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem gates (s : GSWBinaryRandomization.Shape N (count k)) (v : Y) (t : Ks)
    (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) :
    Mixture wire (applyRaw k (transformTranscript s v t) D) ((budget P).eval k) := by
  let f := transformTranscript s v t
  let G := fun a : View ↦ save (f (readRaw a))
  have hg : Builds wire (pull G wire) ((N+1)*count k*W*flipCost N W) := by
    have h := (bundle (IntervalCover.Circuit.Gates.flip
      (show modulus k = 2^W by unfold modulus; rfl) s v t)).subst readRaw
    unfold StoredParity.Circuit.wires stored pull G f
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
    unfold pull at h
    rw [Set.image_image] at h
    exact h
  rw [budget_eval]
  obtain ⟨I,inst,μ,u,hp,h1,hu,ha⟩ := hD
  refine ⟨I,inst,μ,fun i ↦ u i ∘ G,hp,h1,?_,fun a ↦ ha (G a)⟩
  intro i
  have hr := (hu i).subst G
  rw [show pull G {u i} = {u i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

theorem shift_gates (t : Ks) (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) :
    Mixture wire (shift k t D) ((budget P).eval k) :=
  gates k (fun _ ↦ .zero) (fun _ ↦ 0) t P D hD

theorem random_gates (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) :
    Mixture wire (randomize k D) ((budget P).eval k) :=
  JointCompression.mixture ($ᵗ Ks) (D := fun t ↦ rotate k t D)
    (fun t ↦ gates k φ ω t P D hD)

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseFlip
