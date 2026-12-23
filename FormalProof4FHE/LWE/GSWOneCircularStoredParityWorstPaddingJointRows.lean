import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenInverseCost

/-! # Joint parity equations from multiple short row relations -/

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

def jointMatrix (hk : 1 ≤ k) (C : Fin m → Relations k) : PC :=
  Matrix.of fun r j ↦ (if r.2 = j then 1 else 0) - parityHom k hk (lower k (C r.1 r.2 j))

def jointMasks (hk : 1 ≤ k) (X : System k) (C : Fin m → Relations k) : PM :=
  Matrix.of fun r i ↦ parityHom k hk ((rounded k (mixSystem k X (C r.1) 0)).1 r.2 i)

def jointBodies (hk : 1 ≤ k) (X : System k) (C : Fin m → Relations k) : PB :=
  fun r ↦ parityHom k hk ((rounded k (mixSystem k X (C r.1) 0)).2 r.2)

def pairParity (hk : 1 ≤ k) (s : Secret k) : ParityLabels k :=
  fun j ↦ parityHom k hk (productBit k s j)

theorem joint_label (hk : 1 ≤ k) (v : Labels k) (C : Fin m → Relations k) (r : RowIx) :
    (jointMatrix k hk C *ᵥ (parityHom k hk ∘ v)) r =
      parityHom k hk (mixLabels k v (C r.1) 0 r.2) := by
  simp only [jointMatrix,Matrix.mulVec,Matrix.of_apply,dotProduct,sub_mul,ite_mul,one_mul,
    zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Function.comp_apply,mixLabels,Pi.zero_apply,sub_zero,map_sub,map_sum,map_mul]

theorem joint_affine (hk : 1 ≤ k) (s : Secret k) (U : Fin N → Z) :
    parityHom k hk (dotProduct (binaryEmbed s) U) =
      dotProduct (parityHom k hk ∘ U) (binaryEmbed s) := by
  simp only [dotProduct,map_sum,map_mul,parity_embed,Function.comp_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem joint_equations (hk : 1 ≤ k) (s : Secret k) (X : System k)
    (C : Fin m → Relations k) (b : ℕ) (hx : consistent k s X b)
    (ht : ∀ t, marginFits k X (C t) b) :
    jointBodies k hk X C = jointMatrix k hk C *ᵥ pairParity k hk s +
      jointMasks k hk X C *ᵥ binaryEmbed s := by
  funext r
  let Y₀ := mixSystem k X (C r.1) 0
  have he := nearest_row k s (Y₀ r.2) _ _
    (mixed_error k s X (C r.1) 0 b hx r.2) (ht r.1 r.2)
  change parityHom k hk (nearestDigit k (Y₀ r.2).2) =
    (jointMatrix k hk C *ᵥ (parityHom k hk ∘ productBit k s)) r +
    dotProduct (parityHom k hk ∘ (nearestDigit k ∘ (Y₀ r.2).1)) (binaryEmbed s)
  rw [joint_label,he,map_add,joint_affine]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
