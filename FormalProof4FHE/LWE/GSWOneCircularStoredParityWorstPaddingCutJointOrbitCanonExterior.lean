import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonScore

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
variable (p : Pairing k) (c : Edge k → ZMod (radixSize k))
variable (g : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

def Exposed (P : Vertices) :=
  ∃ U : Vertices, ∃ h : U ⊆ p.left, 4 * Amplify.dim k ≤ U.card ∧
    Disjoint P (zone k (sub k p U h))

noncomputable def extreme (P : Vertices) (b' : Bool) :=
  observe k p c (fun s X ↦ flag
    (rareThreshold k P.card (hitCount k P s (fun i ↦ g X i ^^ b'))))

theorem exterior_tail (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (c : Edge i → ZMod (radixSize i))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        ∀ P, Exposed i p P → 0 < P.card → ∀ b', extreme i p c g P b' ≤ ε i := by
  obtain ⟨ε,hε,hu⟩ := Rectangle.upper hl (hitBudget J)
  refine ⟨_,negligible_ofReal_add
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold hε,?_⟩
  filter_upwards [hu,hit_room] with i hi' hk
  rintro a z B hg S ⟨U,h,hc,hd⟩ hs b
  obtain ⟨t,ht,he⟩ := rare_cutoff i S.card hs
  let F := fun v ↦ scoreTest i S B b t (readProfile i v)
  have hx : extreme i a z B S b =
      observe i a z (fun s X ↦ flag (F (profile i (sub i a U h) s) X = true)) := by
    unfold extreme F
    simp only [exact_score i _ S B b t hd]
    simp only [scoreTest,decide_eq_true_eq,he]
  rw [hx,reveal]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (hi' (sub i a U h) _ F hc (fun v ↦ score_gates i S B b t J hg hk _)).trans
    (add_le_add (ideal_score i _ S B b t hd ht) le_rfl)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
