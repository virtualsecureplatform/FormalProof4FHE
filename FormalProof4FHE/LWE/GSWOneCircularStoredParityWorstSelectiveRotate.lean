import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveLinkSecurity

/-! # Flipping the secret only in the remaining controls -/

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

def partialFlip (b : Secret k) (X : Batch k) :=
  fill k I X.1 X.2 (transformTranscript φ ω b X)

def rotateResidual (b : Secret k) : Guess k :=
  fun v ↦ f (save (partialFlip k I b (read v)))

theorem flip_fill (b : Secret k) (A : AType) (y : Body k) (X : Batch k) :
    partialFlip k I b (fill k I A y X) =
      fill k I A y (transformTranscript φ ω b X) := by
  have he (j : Fin M) (hj : I j ≠ true) (l : Fin N) :
      GSWBinaryRandomization.transformChallenge φ ω b (mix k I A X.1) l j =
      GSWBinaryRandomization.transformChallenge φ ω b X.1 l j := by
    simp [GSWBinaryRandomization.transformChallenge,mix,hj]
  apply Prod.ext
  · ext l j
    by_cases hj : I j = true <;>
      simp [partialFlip,fill,mix,transformTranscript,GSWBinaryRandomization.transformChallenge,hj]
  funext j
  by_cases hj : I j = true
  · simp [partialFlip,fill,joinBody,hj]
  simp only [partialFlip,fill,joinBody,transformTranscript,ite_eq_right hj,vecMul,dotProduct,he j hj]

open IntervalCover.Circuit.Gates (gatePoly gate_eval flipCost gates)

theorem rotate_size (b : Secret k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    Fits k (rotateResidual k I f b) ((gatePoly 0 B + 1).eval k) := by
  let H := fun x : Batch k ↦ save (partialFlip k I b x)
  have hg : Builds (batch (modulus k) N M W) (pull H (StoredParity.Circuit.wires k))
      ((N+1)*M*W*flipCost N W) := by
    have h := IntervalCover.Circuit.Gates.flip
      (show modulus k = 2^W by unfold modulus; rfl) φ ω b
    have h0 := input (q := modulus k) (n := N) (m := M) (w := W)
    have he : BatchSize (batch (modulus k) N M W) W (partialFlip k I b) (flipCost N W) := by
      constructor
      · intro l j
        by_cases hj : I j = true
        · simp only [partialFlip,fill,mix,Matrix.of_apply,hj,ite_true]
          exact (h0.mask l j).budget (Nat.zero_le _)
        simp only [partialFlip,fill,mix,Matrix.of_apply,ite_eq_right hj]
        exact h.1 l j
      intro j
      by_cases hj : I j = true
      · simp only [partialFlip,fill,joinBody,hj,ite_true]
        exact (h0.body j).budget (Nat.zero_le _)
      simp only [partialFlip,fill,joinBody,ite_eq_right hj]
      exact h.2 j
    unfold StoredParity.Circuit.wires stored pull H
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
    exact bundle he
  intro i
  have hs := (hf i).subst H
  unfold pull at hs
  rw [Set.image_singleton] at hs
  have ha := (hg.series hs).subst read
  unfold pull at ha
  rw [Set.image_singleton] at ha
  rw [Polynomial.eval_add,Polynomial.eval_one,gate_eval]
  apply ha.budget
  unfold gates
  omega


theorem flip_left (s t : Secret k) : flip (flip t s) s = t := by
  funext j
  simp only [GSWBinaryRandomization.flip]
  cases t j <;> cases s j <;> rfl

def aim (s t : Secret k) : Guess k := fun v ↦ flip (flip t s) (f v)

theorem aim_score (s t : Secret k) :
    score k (aim k f s t) t = expectation (fixedKey (fresh k) t)
      (fun X ↦ if f (save X) = s then (1:ℝ) else 0) := by
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  apply congrArg (expectation _)
  funext X
  have h : aim k f s t (save X) = t ↔ f (save X) = s := by
    unfold aim
    constructor
    · intro he
      exact (Function.LeftInverse.injective (inverse_flip k (flip t s)))
        (he.trans (flip_left k s t).symm)
    intro he
    rw [he,flip_left]
  simp only [h]


theorem frozen_aim (A : AType) (y : Body k) (s t : Secret k) :
    score k (aim k (freeze k I f A y) s t) t =
      expectation ($ᵗ AType) fun B ↦ expectation err fun e ↦
        if f (save (fill k I A y (residualView k B e t))) = s then (1:ℝ) else 0 := by
  rw [aim_score]
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,
    freeze,raw,residualView,readView_storeTranscript,add_right_comm (vecMul _ _) _ (signal _ _ _)]
  rfl

theorem flip_compose (b s t v : Secret k) :
    flip b (flip (flip (flip b t) s) v) =
    flip (flip t s) v := by
  funext j
  simp only [GSWBinaryRandomization.flip]
  cases b j <;> cases t j <;> cases s j <;> cases v j <;> rfl

theorem frozen_rotate (b : Secret k) (A : AType) (y : Body k) (s t : Secret k) :
    |score k (aim k (freeze k I f A y) s (flip b t)) (flip b t) -
      score k (aim k (freeze k I (rotateResidual k I f b) A y) s t) t| ≤ loss k := by
  let F := aim k (freeze k I f A y) s (flip b t)
  have hh : retarget k F b = aim k (freeze k I (rotateResidual k I f b) A y) s t := by
    funext v
    simp only [F,retarget,aim,freeze,rotateResidual,raw,unpack,readView_storeTranscript,flip_fill]
    exact flip_compose k b s t _
  rw [← hh]
  have ha := sampled k F (flip b t)
  have hb := sampled k (retarget k F b) t
  rw [flip_chance] at hb
  change |score k F _ - _| ≤ _
  unfold loss
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
