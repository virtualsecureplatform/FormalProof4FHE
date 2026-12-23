import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonPartial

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

def Demanding (X : Tr) :=
  ∀ U ⊆ S, ∀ C, Certifies k G U X C →
    S.card ≤ 2*U.card → 16*S.card*(k+1) ≤ (2*U.card-S.card)^2 →
      (2*U.card-S.card)*N < factor * ∑ i ∈ U, (C i).card

theorem charge (s : Secret k) (X : Tr) :
    flag (G X = s ∧ ¬ Demanding k G S X) ≤
      ∑ b : Fin (N+1), flag (Partial k G S b.val s X) := by
  unfold flag
  split
  next he =>
    obtain ⟨hs,h⟩ := he
    unfold Demanding at h
    push Not at h
    obtain ⟨U,hu,C,hc,hm,ht,hb⟩ := h
    have hn := Finset.card_le_univ S
    rw [Fintype.card_fin] at hn
    have hv := Finset.card_le_card hu
    let b : Fin (N+1) := ⟨2*U.card-S.card,by omega⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ b))
    have hh : hitCount k U s (G X) = U.card := by simp [hs,hitCount]
    have hp : Partial k G S b.val s X := ⟨ht,U,hu,by rw [hh]; unfold b; simp; omega,C,hc,hb⟩
    exact le_of_eq (ite_eq_left hp).symm
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

noncomputable def cheapSuccess :=
  genuine k (fun s X ↦ flag (G X = s ∧ ¬ Demanding k G S X))

theorem cheap_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (J.eval i)) →
        ∀ S : Finset (Fin (dimension i)), 2 ≤ S.card → cheapSuccess i G S ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := partial_bound hl J
  refine ⟨_,scaled (size+1) hε,?_⟩
  filter_upwards [h] with i hi'
  intro B hb V hv
  have ht := Finset.sum_le_sum (s := Finset.univ (α := Fin (dimension i+1)))
    (fun b _ ↦ hi' B hb V hv b.val)
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq]
  simp only [genuine,← Finset.expect_sum_comm,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at ht
  refine le_trans ?_ ht
  unfold cheapSuccess genuine
  exact Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
    Finset.expect_le_expect fun _ _ ↦ charge i B V _ _

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
