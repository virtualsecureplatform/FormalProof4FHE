import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonDensity

open Filter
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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

namespace Orbit

namespace Canon
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Finset (Fin (dimension k)))

def Costly (X : Tr) (i : Fin N) :=
  ∀ C : Finset (Edge k),
    (∀ a : Offset, (∀ j ∈ C, a j = 0) → G (upperTranslate k X a) i = G X i) →
      N < 2 * factor * C.card

def Many (X : Tr) := S.card < 4 * (S.filter (Costly k G X)).card

theorem many_of_demanding (X : Tr) (hs : 64*(k+1) ≤ S.card)
    (hd : Demanding k G S X) : Many k G S X := by
  by_contra! hn
  unfold Many at hn
  let U := S.filter fun i ↦ ¬ Costly k G X i
  have hu : U ⊆ S := Finset.filter_subset _ _
  have he : (S.filter (Costly k G X)).card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hq : S.card ≤ 2 * (2*U.card-S.card) := by omega
  have hm : 16*S.card*(k+1) ≤ (2*U.card-S.card)^2 := by
    have h₁ := Nat.mul_le_mul_right S.card hs
    have h₂ := Nat.mul_le_mul hq hq
    nlinarith only [h₁,h₂]
  have hh (i : Fin N) : ∃ C : Finset (Edge k), i ∈ U →
      (∀ a : Offset, (∀ j ∈ C, a j = 0) → G (upperTranslate k X a) i = G X i) ∧
        2 * factor * C.card ≤ N := by
    by_cases hi' : i ∈ U
    · have ha := (Finset.mem_filter.mp hi').2
      unfold Costly at ha
      push Not at ha
      obtain ⟨C,hc,hl⟩ := ha
      exact ⟨C,fun _ ↦ ⟨hc,hl⟩⟩
    exact ⟨∅,fun h ↦ False.elim (hi' h)⟩
  choose C hc using hh
  have ht := hd U hu C (fun i hi' ↦ (hc i hi').1) (by omega) hm
  have hb := Finset.sum_le_sum (s := U) (fun i hi' ↦ (hc i hi').2)
  rw [← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at hb
  have hv := Nat.mul_le_mul_right N (show U.card ≤ 2 * (2*U.card-S.card) by omega)
  rw [mul_assoc] at hb hv
  omega

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
