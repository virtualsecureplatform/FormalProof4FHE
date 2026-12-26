import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonCircuit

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

theorem difference (hk : 1 ≤ k) (X : Tr) (a : Offset) (ha : a ∈ K) :
    ∃ b ∈ kernel k K p hk, step k K p (upperTranslate k X a) =
      upperTranslate k (step k K p X) b := by
  let Y := upperTranslate k X a
  let b := a + deltaOf k K p Y - deltaOf k K p X
  have hb : b ∈ K := K.sub_mem (K.add_mem ha (step_mem k K p Y)) (step_mem k K p X)
  have he : step k K p Y = upperTranslate k (step k K p X) b := by
    unfold step Y
    rw [twice,twice]
    unfold b Y
    rw [add_sub_cancel]
  refine ⟨b,⟨hb,?_⟩,he⟩
  have ht := clear k K p hk Y
  rw [he,response k K p hk _ _ hb,clear k K p hk,Bool.xor_false] at ht
  exact ht

def SectionMap (A : (Tr) → (Tr)) :=
  (∀ X, ∃ a ∈ K, A X = upperTranslate k X a) ∧
  ∀ X, ∀ a ∈ K, A (upperTranslate k X a) = A X


theorem section_map (hk : 1 ≤ k) (n : ℕ) (h : Fintype.card K ≤ 2^n) :
    ∃ A, SectionMap k K A ∧ Builds Src (pull A Src) (n * stepCost k) := by
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases hn : ∃ v ∈ K, v ≠ 0
    · obtain ⟨p⟩ := pivot k K hk hn
      have ht := halves k K p hk
      cases n with
      | zero =>
        have := Fintype.card_pos (α := kernel k K p hk)
        rw [pow_zero] at h
        omega
      | succ t =>
        rw [pow_succ] at h
        obtain ⟨A,⟨ha,hb⟩,hg⟩ := ih t (Nat.lt_succ_self t) (kernel k K p hk) (by omega)
        refine ⟨A ∘ step k K p,⟨?_,?_⟩,?_⟩
        · intro X
          obtain ⟨a,hm,he⟩ := ha (step k K p X)
          refine ⟨_,K.add_mem (step_mem k K p X) hm.1,?_⟩
          rw [Function.comp_apply,he,step,twice]
        · intro X a hm
          obtain ⟨b,hu,he⟩ := difference k K p hk X a hm
          simp only [Function.comp_apply,he,hb _ b hu]
        rw [Nat.succ_mul,add_comm]
        simpa only [pull,Set.image_image,Function.comp_assoc] using!
          (step_gates k K p hk).series (hg.subst (step k K p))
    push Not at hn
    refine ⟨id,⟨fun X ↦ ⟨0,K.zero_mem, by simp [upperTranslate]⟩,?_⟩,?_⟩
    · intro X a ha
      simp [hn a ha,upperTranslate]
    apply Builds.budget _ (Nat.zero_le _)
    apply Builds.wires
    rintro _ ⟨g,hg,rfl⟩
    exact hg

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
