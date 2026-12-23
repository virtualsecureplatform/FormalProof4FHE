import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointDecoding

/-! # Scalar directions with a bounded integer correction list -/

open OracleComp Matrix Filter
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

variable {ι β γ : Type} [AddCommGroup β]

def projection (P : Pattern k ι β) (w : Fin N → ι) (s : Secret k) (a : β) : Z :=
  ∑ i, (binaryEmbed s i : Z) * P.coeff (w i) a

def Covers (P : Pattern k ι β) (q : Z) (U : γ → β → Z) :=
  ∀ w s, ∃ g, ∀ a, ∃ z, U g a = projection k P w s a + q*z

def scalar (hk : 1 ≤ k) (hd : m < 2^d) : Pattern k (Fin (m+1)) (Z) where
  coeff i := AddMonoidHom.mulLeft (i.val : Z)
  step := 2^d
  separate := by
    intro i j h
    obtain ⟨a,ha⟩ := Overlap.wrong d (Disclosure.Selective.Counts.radix_size k hk) hd i j h
    refine ⟨a,?_⟩
    change (i.val : Z)*a = 2^d + (j.val : Z)*a
    rw [ha,sub_mul,sub_add_cancel]

def scalarMenu (m : ℕ) (g : Fin (N*m+1)) (a : Z) : Z := g.val*a

theorem scalar_covers (hk : 1 ≤ k) (hd : m < 2^d) :
    Covers k (scalar k hk hd) 0 (scalarMenu k m) := by
  intro w s
  let t := fun i ↦ if s i then (w i).val else 0
  have ht : ∑ i, t i ≤ N*m := by
    refine le_trans (b := ∑ _i : Fin N, m) (Finset.sum_le_sum ?_) (by simp)
    intro i _
    unfold t
    split
    · exact Nat.le_of_lt_succ (w i).isLt
    omega
  refine ⟨⟨_,Nat.lt_succ_of_le ht⟩,fun a ↦ ⟨0,?_⟩⟩
  simp only [scalarMenu,projection,Nat.cast_sum,Finset.sum_mul,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> simp [binaryEmbed,hs,t,scalar]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
