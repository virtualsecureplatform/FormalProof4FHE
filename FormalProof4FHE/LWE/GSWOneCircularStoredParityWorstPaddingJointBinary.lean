import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointReconstruct

/-! # Computing the stacked binary matrix and the affine right side -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

local notation "K₂" => ZMod 2
local notation "RowIx" => Fin m × Edge k
local notation "PC" => Matrix (Fin m × Edge k) (Edge k) K₂
local notation "PM" => Matrix (Fin m × Edge k) (Fin N) K₂
local notation "PB" => (Fin m × Edge k) → K₂

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)

theorem lowest_bit (hk : 1 ≤ k) (x : T) :
    Eigen.flag (parityHom k hk (lower k x)) = (word ww x).getLsbD 0 := by
  have hw : 0 < ww := by rw [Disclosure.Selective.Counts.high_width k hk]; unfold scale; omega
  have he : ∀ z : K₂, Eigen.flag z = decide (z.val = 1) := by decide
  have hl : lower k x = (↑x.val : Z) :=
    (congrArg (lower k) (ZMod.natCast_zmod_val x)).symm.trans (map_natCast _ _)
  rw [he,hl,map_natCast,ZMod.val_natCast,word,BitVec.getLsbD_ofNat,decide_eq_true hw,
    Bool.true_and,Nat.testBit_zero]

theorem lowest_gates (hk : 1 ≤ k) (f : Batch k → T) (a : ℕ) (h : Has raw ww f a) :
    Eigen.Bit raw (fun X ↦ parityHom k hk (lower k (f X))) a := by
  have hw : 0 < ww := by rw [Disclosure.Selective.Counts.high_width k hk]; unfold scale; omega
  simp only [Eigen.Bit,lowest_bit k hk]
  exact (h.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ⟨⟨0,hw⟩,rfl⟩))).budget (by omega)

def stackReady (C : Stack k m) (a : ℕ) := ∀ t, readyMix k (fun X ↦ C X t) a

noncomputable def jointBase (P J : Polynomial ℕ) := relationCost P J + (0+J+1)

theorem joint_ready (hk : 1 ≤ k) (H : Builder k) (C : Stack k m) (P J : Polynomial ℕ)
    (h : built k H (P.eval k)) (hc : stackReady k C (J.eval k)) :
    Eigen.Entries raw (fun X ↦ jointMatrix k hk (C X)) ((jointBase P J).eval k) ∧
    Eigen.Entries raw (fun X ↦ jointMasks k hk (H X) (C X)) ((jointBase P J).eval k) ∧
    ∀ r, Eigen.Bit raw (fun X ↦ jointBodies k hk (H X) (C X) r) ((jointBase P J).eval k) := by
  simp only [jointBase,Polynomial.eval_add,Polynomial.eval_zero,Polynomial.eval_one]
  refine ⟨?_,?_,?_⟩
  · intro r l
    have hu := lowest_gates k hk (fun X ↦ C X r.1 r.2 l) (J.eval k) (hc r.1 r.2 l)
    exact Builds.budget (Eigen.bit_op (Eigen.bit_const raw (if r.2 = l then 1 else 0))
      hu (· - ·)) (Nat.le_add_left _ _)
  · intro r i
    exact Builds.budget (mix_mask k hk H (fun X ↦ C X r.1) P J h (hc r.1) r.2 i)
      (Nat.le_add_right _ _)
  intro r
  exact Builds.budget (mix_body k hk H (fun X ↦ C X r.1) P J h (hc r.1) 0 r.2)
    (Nat.le_add_right _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
