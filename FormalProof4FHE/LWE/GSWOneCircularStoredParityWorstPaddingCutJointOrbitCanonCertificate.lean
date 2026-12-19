import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonExpense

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

noncomputable def certified :=
  genuine k (fun s X ↦ flag ((∀ i ∈ S, G X i = s i) ∧ Cheap k G S X))

theorem certified_le (hk : 9 ≤ k) (hn : 2 ≤ N) :
    certified k G S ≤ genuine k (event k G S ((S.card:ℝ)/4)) := by
  unfold certified genuine
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro x _
  let X := coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x)
  refine le_trans ?_ (protected_le k G S ((S.card:ℝ)/4) s X)
  simp only [flag]
  split
  next he =>
    obtain ⟨ha,hc⟩ := he
    have hh : hitCount k S s (G X) = S.card := by
      unfold hitCount
      calc
        _ = ∑ _i ∈ S, 1 := Finset.sum_congr rfl (fun i hi' ↦ ite_eq_left (ha i hi').symm)
        _ = _ := by simp
    have hs : strong k G S ((S.card:ℝ)/4) s X := by
      unfold strong
      rw [hh]
      linarith
    exact le_of_eq (ite_eq_left (And.intro hs (light_of_cheap k G S hk hn X hc))).symm
  split <;> norm_num

theorem certificate_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (J.eval i)) →
        ∀ S : Finset (Fin (dimension i)), 16*(i+1) ≤ S.card → certified i G S ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := genuine_bound hl J
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop 9] with i hi' hk
  intro B hb V hv
  have hn := Finset.card_le_univ V
  rw [Fintype.card_fin] at hn
  refine (certified_le i B V hk (by omega)).trans (hi' B hb V (by omega) _ ?_ ?_)
  · have : 0 < V.card := by omega
    positivity
  have he : 16*((i:ℝ)+1) ≤ V.card := by exact_mod_cast hv
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) V.card)]

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
