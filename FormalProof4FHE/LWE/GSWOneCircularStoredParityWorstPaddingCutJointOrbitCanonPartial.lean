import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonCertificate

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

/-- The subset, certificates and surplus can depend on the entire draw. -/
def Partial (b : ℕ) (s : Secret k) (X : Tr) :=
  16*S.card*(k+1) ≤ b^2 ∧
    ∃ U ⊆ S, S.card + b ≤ 2 * hitCount k U s (G X) ∧
      ∃ C, Certifies k G U X C ∧ factor * (∑ i ∈ U, (C i).card) ≤ b*N

theorem partial_event (hk : 9 ≤ k) (hn : 2 ≤ N) (b : ℕ) (s : Secret k) (X : Tr) :
    flag (Partial k G S b s X) ≤ event k G S ((b:ℝ)/4) s X := by
  unfold flag event
  split
  next he =>
    obtain ⟨_,U,hu,hh,C,hc,hb⟩ := he
    have hw (j) : 0 ≤ multiplicity k U C j :=
      Finset.sum_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
    have ht : 2 * pairs (widthOfRegion k) * (∑ j, multiplicity k U C j) ≤ pairs N * ((b:ℝ)/4) := by
      rw [total]
      exact expense k hk hn _ _ hb
    refine le_of_eq (ite_eq_left ⟨multiplicity k U C,hw,ht,?_⟩).symm
    intro V a ha
    have hm : (hitCount k U s (G (upperTranslate k X a)):ℝ) ≤
        hitCount k S s (G (upperTranslate k X a)) := by
      unfold hitCount
      exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦ Nat.zero_le _)
    have h' : (S.card:ℝ) + b ≤ 2 * (hitCount k U s (G X):ℝ) := by exact_mod_cast hh
    linarith only [h',hm,change_count k G U X C hc V a ha s]
  unfold flag
  split <;> norm_num

theorem partial_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (J.eval i)) →
        ∀ S : Finset (Fin (dimension i)), 2 ≤ S.card → ∀ b,
          genuine i (fun s X ↦ flag (Partial i G S b s X)) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := genuine_bound hl J
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine ⟨_,hm,?_⟩
  filter_upwards [h,eventually_ge_atTop 9] with i hi' hk
  intro B hb V hv b
  have hn := hv.trans (Finset.card_le_univ V)
  rw [Fintype.card_fin] at hn
  by_cases ht : 16*V.card*(i+1) ≤ b^2
  · have hp : 0 < b := Nat.pos_of_ne_zero (fun hzero ↦ by
      rw [hzero,zero_pow (by decide : 2 ≠ 0)] at ht
      have : 0 < V.card := by omega
      exact (not_le.mpr (by positivity)) ht)
    have he : 16*(V.card:ℝ)*(i+1) ≤ (b:ℝ)^2 := by exact_mod_cast ht
    refine le_trans ?_ ((hi' B hb V hv ((b:ℝ)/4) (by positivity) (by linarith)).trans (le_max_left _ _))
    unfold genuine
    exact Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
      Finset.expect_le_expect fun _ _ ↦ partial_event i B V hk hn b _ _
  simp [genuine,flag,Partial,ht]

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
