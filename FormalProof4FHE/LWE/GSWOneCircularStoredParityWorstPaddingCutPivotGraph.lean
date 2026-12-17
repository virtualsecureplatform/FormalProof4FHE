import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareLimit

/-! # Retaining a prefix of the products disjoint from the challenge -/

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


noncomputable def keep (r : ℕ) (l : Edge k) : Bool :=
  decide ((π l).val < r ∧ ¬ touchesPins k (pairEnds k j) l)

noncomputable def view (r : ℕ) (s : Secret k) (X : PairRows) :=
  graphView k (keep k j π r) s X

omit [NeZero u] in
theorem first (s : Secret k) (X : PairRows) :
    view k j π 0 s X = deletePair k s X := by
  simp [view,keep,graphView,bumpBody,upperTranslate]

omit [NeZero u] in
theorem last (s : Secret k) (X : PairRows) :
    view k j π E₀ s X = trimmed k (pairEnds k j) s X := by
  have he : (fun l ↦ keep k j π E₀ l && productPattern k s l) =
      othersPattern k (pairEnds k j) s := by
    funext l
    by_cases hh : touchesPins k (pairEnds k j) l <;>
      simp [keep,(π l).isLt,othersPattern,hh]
  unfold view graphView trimmed
  rw [he]

def active (l : Edge k) (s : Secret k) : Prop :=
  ¬ touchesPins k (pairEnds k j) l ∧ productPattern k s l = true

set_option maxHeartbeats 600000 in
omit [NeZero u] in
theorem advance (r : Fin E₀) (s : Secret k) (X : PairRows) :
    view k j π (r.val+1) s X =
      if active k j (π.symm r) s then
        slide k (Pi.single (π.symm r) 1) (view k j π r.val s X)
      else view k j π r.val s X := by
  have rel (l : Edge k) (hn : l ≠ π.symm r) :
      keep k j π (r.val+1) l = keep k j π r.val l := by
    have hh : (π l).val ≠ r.val := fun e ↦ hn (π.eq_symm_apply.mpr (Fin.ext e))
    simp only [keep,show (π l).val < r.val+1 ↔ (π l).val < r.val by omega]
  split <;> rename_i h <;> refine Prod.ext rfl ?_ <;> funext l
  all_goals
    by_cases hl : l = π.symm r
    · subst l
      simp only [active] at h
      simp [view,graphView,bumpBody,upperTranslate,slide,changeUpper,offsetTable,keep]
      grind
    · simp [view,graphView,bumpBody,upperTranslate,slide,changeUpper,offsetTable,
        rel l hl,Pi.single_eq_of_ne hl]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
