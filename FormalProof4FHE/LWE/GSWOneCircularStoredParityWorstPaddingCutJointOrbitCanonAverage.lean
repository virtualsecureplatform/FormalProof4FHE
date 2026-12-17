import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonCost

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
section
variable {α : Type} [AddCommGroup α] [Fintype α]
variable (H K : AddSubgroup α) (F : α → ℝ)

theorem join_avg : avg (H ⊔ K) F 0 = 𝔼 h : H, avg K F h.val := by
  let J := H ⊔ K
  have he (x : α) (hx : x ∈ J) :
      (𝔼 h : H, avg K F (h.val + x)) = 𝔼 h : H, avg K F h.val := by
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    apply Fintype.expect_equiv (Equiv.addRight (⟨a,ha⟩ : H))
    intro h
    rw [← add_assoc,invariant K F _ b hb]
    rfl
  calc
    _ = 𝔼 h : H, 𝔼 c : K, avg J F (0 + (c.val + h.val)) := by
      have hx (h : H) (c : K) : c.val + h.val ∈ J :=
        J.add_mem ((le_sup_right : K ≤ J) c.property) ((le_sup_left : H ≤ J) h.property)
      simp only [invariant J F _ _ (hx _ _),Finset.expect_const,Finset.univ_nonempty]
      rfl
    _ = 𝔼 x : J, 𝔼 h : H, avg K F (h.val+x.val) := by
      rw [Finset.expect_comm (s := Finset.univ (α := J))]
      apply Finset.expect_congr rfl
      intro h _
      unfold avg
      rw [Finset.expect_comm]
      simp only [add_zero,add_comm,add_left_comm]
    _ = _ := by simp [he _ (Subtype.property _)]

theorem retain (hp : ∀ x, 0 ≤ F x) :
    (Fintype.card H : ℝ) * avg H F 0 ≤
      (Fintype.card (H ⊔ K : AddSubgroup α) : ℝ) * avg (H ⊔ K) F 0 := by
  have hi (L : AddSubgroup α) : (Fintype.card L : ℝ) * avg L F 0 = ∑ a : L, F a.val := by
    simp only [avg,add_zero,Fintype.expect_eq_sum_div_card]
    field_simp
  rw [hi,hi]
  let e : H → (H ⊔ K : AddSubgroup α) := fun x ↦ ⟨x.val,(le_sup_left : H ≤ H ⊔ K) x.property⟩
  have hin : Function.Injective e := fun x y h ↦ Subtype.ext (congrArg (fun a : (H ⊔ K : AddSubgroup α) ↦ a.val) h)
  rw [← Finset.sum_image (f := fun a : (H ⊔ K : AddSubgroup α) ↦ F a.val)
    (s := Finset.univ) hin.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ hp _)
end

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
