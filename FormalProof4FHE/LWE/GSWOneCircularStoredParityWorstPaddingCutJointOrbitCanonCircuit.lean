import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonKernel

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

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))

variable (p : Pivot k K)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has constant plus adder)

theorem read_wire : Builds Src {read k K p} 0 := by
  apply Builds.wires
  apply Set.singleton_subset_iff.mpr
  have he : read k K p = fun X : Tr ↦
      (word (upperLength k) (X.2 p.j).2).getLsbD p.i := by
    funext X
    simp only [read,digit,word,BitVec.getLsbD_ofNat,decide_eq_true p.lt,Bool.true_and]
  rw [he]
  exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨p.j,⟨p.i,p.lt⟩,rfl⟩),rfl⟩

def stepCost := E₀ * upperLength k * (upperLength k + adder (upperLength k))

theorem step_word (hk : 1 ≤ k) (j : Edge k) :
    Has Src (upperLength k) (fun X ↦ ((step k K p X).2 j).2)
      (upperLength k + adder (upperLength k)) := by
  have ht : Has Src (upperLength k) (fun X ↦ (X.2 j).2) 0 := by
    apply Builds.wires
    rintro _ ⟨d,rfl⟩
    exact Or.inr ⟨_,Or.inr (Set.mem_iUnion.mpr ⟨j,d,rfl⟩),rfl⟩
  have hu := IntervalCover.Circuit.Gates.Validation.select (read_wire k K p)
    (constant (p.v j) (w := upperLength k))
  simpa only [step,upperTranslate,deltaOf,ite_apply,Pi.zero_apply,zero_add,mul_one] using!
    plus (radix k hk) ht hu

theorem step_gates (hk : 1 ≤ k) :
    Builds Src (pull (step k K p) Src) (stepCost k) := by
  have hall := IntervalCover.Circuit.Gates.Elimination.collect
    (f := fun j X ↦ ((step k K p X).2 j).2) (step_word k K p hk)
  unfold stepCost
  rw [← Nat.add_zero (E₀ * upperLength k * _)]
  refine hall.series (n := 0) (Builds.wires ?_)
  rintro _ ⟨g,hg,rfl⟩
  rcases hg with hl|⟨a,ha,rfl⟩
  · obtain ⟨a,ha,rfl⟩ := hl
    exact Or.inl (Or.inl ⟨a,ha,rfl⟩)
  rcases ha with hm|hh
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hj
    obtain ⟨o,rfl⟩ := hi'
    exact Or.inl (Or.inr ⟨_,Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,o,rfl⟩⟩),rfl⟩)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
  obtain ⟨o,rfl⟩ := hj
  exact Or.inr ⟨(j,o),rfl⟩

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
