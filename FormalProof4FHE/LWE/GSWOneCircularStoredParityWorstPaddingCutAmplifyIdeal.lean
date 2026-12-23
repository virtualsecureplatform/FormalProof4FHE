import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyFlood

/-! # Comparison with fresh pair equations for each narrow error vector -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

variable (hw : (width k - cutoff k)+(width k - cutoff k) ≤ width ℓ)

noncomputable def shiftTest (b : ℕ) (y : Edge k → Fin (2*b+1)) (F : System k → Bool) :=
  F ∘ addRows k (fun j ↦ (0,noise b y j))

theorem real_row (s : Secret k) (e : Err) (he : e ∈ support Thin)
    (F : System k → Bool) (r : ℕ) :
    (𝔼 B, 𝔼 x, flag (F (basicRows k B s (noise r x)) = true)) ≤
      (𝔼 A : Recycle.Table Vec M, 𝔼 c : Tape, 𝔼 y,
        flag (shiftTest k (r+radius ℓ) y F
          (expandRows k hw c (Recycle.encode (binaryEmbed s) A e)) = true)) +
        toll k r (radius ℓ) + maskLoss k ℓ := by
  let P := fun B x ↦ F (basicRows k B s x) = true
  have hh (x : Edge k → Fin (2*r+1)) := (abs_le.mp
    (mask_bound k hw (fun B ↦ P B (noise r x)))).1
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ hh x)
  simp only [Finset.expect_const Finset.univ_nonempty,Finset.expect_sub_distrib] at ht
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Edge k → Fin (2*r+1)))
    (Finset.univ : Finset (Recycle.Table Vec M)),
    Finset.expect_comm (Finset.univ : Finset (Edge k → Fin (2*r+1)))
      (Finset.univ : Finset (Tape)),
    Finset.expect_comm (Finset.univ : Finset (Edge k → Fin (2*r+1)))
      (Finset.univ : Finset (Coefficients k))] at ht
  have hh' (A : Recycle.Table Vec M) (c : Tape) := flood k r (radius ℓ) _
    (perturb_bound k hw e he c) (P (masks k hw (Recycle.mix A c)))
  have hu := Finset.expect_le_expect (s := Finset.univ) (fun A _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun c _ ↦ hh' A c))
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hu
  have eq (B : Coefficients k) (a : NoiseT) (y : Edge k → Fin (2*(r+radius ℓ)+1)) :
      shiftTest k (r+radius ℓ) y F (basicRows k B s a) =
        F (basicRows k B s (a + noise (r+radius ℓ) y)) := by
    unfold shiftTest
    rw [Function.comp_apply]
    congr 1
    funext j
    simp [addRows,basicRows,add_assoc]
  simp only [signal,eq]
  unfold P at ht hu
  linarith only [ht,hu]

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
