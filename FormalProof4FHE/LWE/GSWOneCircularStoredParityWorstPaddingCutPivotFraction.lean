import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotTail

/-! # The remaining positions occupy a vanishing fraction of all pairs -/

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



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


theorem cross_pairs (n : ℕ) (h : 2*n ≤ N) : n^2 ≤ E₀ := by
  let e : Fin n × Fin n → Edge k := fun p ↦
    ⟨(⟨p.1.val,by omega⟩,⟨n+p.2.val,by omega⟩),by
      change p.1.val < n+p.2.val
      omega⟩
  have he : Function.Injective e := by
    intro a b hab
    have hx := congrArg (fun l : Edge k ↦ l.val.1.val) hab
    have hy := congrArg (fun l : Edge k ↦ l.val.2.val) hab
    change a.1.val = b.1.val at hx
    change n+a.2.val = n+b.2.val at hy
    exact Prod.ext (Fin.ext hx) (Fin.ext (Nat.add_left_cancel hy))
  simpa only [Fintype.card_prod,Fintype.card_fin,sq] using Fintype.card_le_of_injective e he

theorem sparse_suffix (c : ℕ) :
    ∀ᶠ i in atTop, c * Amplify.dim i ^ 2 ≤ Fintype.card (Edge i) := by
  filter_upwards [Amplify.sparse (2*c)] with i hi'
  rw [mul_assoc] at hi'
  refine le_trans ?_ (cross_pairs i _ hi')
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)

theorem block_fit :
    ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)), U.card = Amplify.dim i := by
  filter_upwards [Amplify.sparse 1] with i hi'
  have hh : Amplify.dim i ≤ (Finset.univ : Finset (Fin (dimension i))).card := by
    simpa using hi'
  obtain ⟨U,_,hu⟩ := Finset.exists_subset_card_eq hh
  exact ⟨U,hu⟩

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
