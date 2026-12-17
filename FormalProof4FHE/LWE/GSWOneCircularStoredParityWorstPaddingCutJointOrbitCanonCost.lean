import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonSection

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
noncomputable def cost : Polynomial ℕ :=
  let w := 2*(Polynomial.X+1)
  (w*(size*size))*(size*size*w*(w+w*(4*w+2)))

theorem cost_bound : bits k * stepCost k ≤ cost.eval k := by
  have hc : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  simp only [cost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat,size_eq,bits,stepCost,upperLength,
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.adder]
  gcongr

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))

theorem normalize (hk : 1 ≤ k) :
    ∃ A, SectionMap k K A ∧ Builds Src (pull A Src) (cost.eval k) := by
  obtain ⟨A,ha,hg⟩ := section_map k K hk (bits k)
    ((Fintype.card_le_of_injective (Subtype.val : K → (Offset)) Subtype.val_injective).trans (room k hk))
  exact ⟨A,ha,hg.budget (cost_bound k)⟩

noncomputable def budgetOf (P : Polynomial ℕ) := cost + (planBudget 0 + P)

theorem compose (hk : 1 ≤ k) (A : (Tr) → (Tr)) (ha : Builds Src (pull A Src) (cost.eval k))
    (c : Offset) (P : Polynomial ℕ) (f : (Tr) → Bool) (hf : Builds Src {f} (P.eval k)) :
    Builds Src {fun X ↦ f (upperTranslate k (A X) c)} ((budgetOf P).eval k) := by
  have he : (fun X : Tr ↦ f (upperTranslate k X c)) =
      f ∘ slide k (fun j ↦ (c j).val) := by
    funext X
    simp [slide,changeUpper,offsetTable,upperTranslate]
  have hu := slide_gates k hk P f hf (fun j ↦ (c j).val)
  rw [← he] at hu
  rw [budgetOf,Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using! ha.series (hu.subst A)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
