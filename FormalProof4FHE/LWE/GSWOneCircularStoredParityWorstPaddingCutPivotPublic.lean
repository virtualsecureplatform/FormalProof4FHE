import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotSecurity

/-! # Public random shifts on unexposed disjoint high bodies -/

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


local notation "Tape" => Edge k → Z
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

noncomputable def hide (r : ℕ) (z : Tape) (l : Edge k) : Z :=
  if r ≤ (π l).val ∧ ¬ touchesPins k (pairEnds k j) l then z l else 0

noncomputable def expose (r : ℕ) (z : Tape) (X : PairRows) :=
  upperTranslate k X (hide k j π r z)

omit [NeZero u] in
theorem restore (r : Fin E₀) (z : Tape) (X : PairRows) :
    expose k j π r.val z X =
      upperTranslate k (expose k j π (r.val+1) z X)
        (Pi.single (π.symm r) (hide k j π r.val z (π.symm r))) := by
  refine Prod.ext rfl ?_
  funext l
  by_cases hl : l = π.symm r
  · subst l
    simp [expose,upperTranslate,hide]
  have hn : (π l).val ≠ r.val := fun e ↦ hl (π.eq_symm_apply.mpr (Fin.ext e))
  simp [expose,upperTranslate,hide,Pi.single_eq_of_ne hl,
    show r < π l ↔ r ≤ π l by omega]

omit [NeZero u] in
theorem complete (z : Tape) (X : PairRows) : expose k j π E₀ z X = X := by
  have hh (l : Edge k) : ¬ E₀ ≤ (π l).val := not_le.mpr (π l).isLt
  simp [expose,upperTranslate,hide,hh]

noncomputable def products (s : Secret k) (l : Edge k) : Z :=
  if othersPattern k (pairEnds k j) s l then 1 else 0

omit [NeZero u] in
theorem blind (s : Secret k) (z : Tape) (X : PairRows) :
    expose k j π 0 z (trimmed k (pairEnds k j) s X) =
      upperTranslate k (deletePair k s X) (hide k j π 0 (z + products k j s)) := by
  refine Prod.ext rfl ?_
  funext l
  by_cases hh : touchesPins k (pairEnds k j) l <;>
    simp [expose,upperTranslate,trimmed,bumpBody,hide,products,othersPattern,hh,add_assoc,add_comm]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
