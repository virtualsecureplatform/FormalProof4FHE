import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonLight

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
local notation "Perms" => Equiv.Perm (Fin N)
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Finset (Fin (dimension k))) (d' : ℝ)

noncomputable def genuine (F : Secret k → (Tr) → ℝ) :=
  𝔼 s : Secret k, 𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      F s (coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x))

theorem experiment (hn : 2 ≤ N) (hd : 0 < d') (ht : (S.card:ℝ)*(k+1) ≤ d'^2)
    (U : Vertices) (hu : U.card = widthOfRegion k) (p : Perms → Pairing k)
    (hz : ∀ σ, zone k (p σ) ⊆ region k U σ) :
    genuine k (event k G S d') ≤ 2 * 𝔼 σ : Perms, deviation k (p σ) 0 G S := by
  unfold genuine deviation observe
  rw [Finset.expect_comm (s := Finset.univ (α := Perms)),Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  rw [Finset.expect_comm (s := Finset.univ (α := Perms)),Finset.mul_expect]
  apply Finset.le_expect Finset.univ_nonempty
  intro r _
  rw [Finset.expect_comm (s := Finset.univ (α := Perms)),Finset.mul_expect]
  apply Finset.expect_le_expect
  intro A _
  rw [Finset.expect_comm (s := Finset.univ (α := Perms)),Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ ↦ pointwise k G S d' hn hd ht U hu p hz s _ r

theorem genuine_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (J.eval i)) →
        ∀ S : Finset (Fin (dimension i)), 2 ≤ S.card →
          ∀ d : ℝ, 0 < d → (S.card:ℝ)*(i+1) ≤ d^2 → genuine i (event i G S d) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := overlap_bound hl J
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  filter_upwards [h,Amplify.sparse 17] with i hi' hs
  intro B hb W hw d hd ht
  have hx := Blur.Binary.dim_lower i
  have hr : widthOfRegion i ≤ (Finset.univ : Finset (Fin (dimension i))).card := by
    rw [Finset.card_univ,Fintype.card_fin,widthOfRegion]
    omega
  obtain ⟨U,_,hu⟩ := Finset.exists_subset_card_eq hr
  choose p hp hz using choose_packing i U hu
  refine (experiment i B W d (by omega) hd ht U hu p hz).trans ?_
  rw [two_mul]
  have hh := Finset.expect_le Finset.univ_nonempty (fun σ _ ↦ hi' (p σ) 0 B hb (hp σ) W hw)
  exact add_le_add hh hh

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
