import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMenuCover

/-! # Exact statistics of the shared mask offsets -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


omit [NeZero u] in
theorem label_cover (a : Layout k m) {ι : Type} [Fintype ι] (label : Secret k → ι)
    (f : (PairRows) → Bool)
    (h : ∀ s t, label s = label t → ∀ X, f X = true →
      f (move k a (secretOffset k a s - secretOffset k a t) X) = true) :
    ∃ C : Finset (Vec), C.card ≤ Fintype.card ι ∧ Covers k a C f := by
  let pick := Function.invFun label
  refine ⟨Finset.univ.image (fun i ↦ -secretOffset k a (pick i)),Finset.card_image_le,?_⟩
  intro s X hx
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (label s)),?_⟩
  rw [← sub_eq_add_neg]
  exact h s _ (Function.invFun_eq ⟨s,rfl⟩).symm X hx

def Balanced (a : Layout k m) (S : Finset ↥a.U) (f : (PairRows) → Bool) :=
  ∀ (z : Vec), (∑ i ∈ S, z (a.slot i)) = 0 → ∀ X, f (move k a z X) = f X

omit [NeZero u] in
theorem balanced_cover (a : Layout k m) (S : Finset ↥a.U) (f : (PairRows) → Bool) (h : Balanced k a S f) :
    ∃ C : Finset (Vec), C.card ≤ S.card + 1 ∧ Covers k a C f := by
  let wt : Secret k → Fin (S.card+1) := fun s ↦
    ⟨(S.filter (fun i : ↥a.U ↦ s i.val = true)).card,
      Nat.lt_succ_of_le (by exact
        (Finset.card_filter_le S (fun i : ↥a.U ↦ s i.val = true)))⟩
  have hw (s : Secret k) :
      (∑ i ∈ S, secretOffset k a s (a.slot i)) = ((wt s).val : Z) := by
    simp [wt,offset_on]
  rw [← Fintype.card_fin (S.card+1)]
  apply label_cover k a wt f
  intro s t he X hx
  rw [h _ (by simp only [Pi.sub_apply,Finset.sum_sub_distrib,hw,he,sub_self]),hx]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
