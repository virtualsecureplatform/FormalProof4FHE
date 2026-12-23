import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexSensitivity

/-! # Retained products and arbitrary affine replacements -/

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


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

noncomputable def freeEdges (j : Edge k) : Edges :=
  Finset.univ.filter (fun l ↦ ¬touchesPins k (pairEnds k j) l)

def entryValue (s : Secret k) (y : (Fin N → Z) × Z) :=
  y.2 - dotProduct (binaryEmbed s) y.1

def mixedEntry (L : Edges) (Y : Table) (s : Secret k) (l : Edge k) : Z :=
  if l ∈ L then productBit k s l else entryValue k s (Y l)

def mixedView (L : Edges) (Y : Table) (s : Secret k) (X : PairRows) :=
  upperTranslate k (deletePair k s X) (mixedEntry k L Y s)

omit [NeZero u] in
theorem mixed_start (j : Edge k) (s : Secret k) (X : PairRows) :
    mixedView k (freeEdges k j) 0 s X = trimmed k (pairEnds k j) s X := by
  unfold mixedView trimmed bumpBody
  apply congrArg (upperTranslate k _)
  funext l
  by_cases h : touchesPins k (pairEnds k j) l <;>
    cases ha : s l.val.1 <;> cases hb : s l.val.2 <;>
    simp [mixedEntry,freeEdges,h,entryValue,othersPattern,productBit,productPattern,
      binaryEmbed,ha,hb]

def mixedTable (U : Finset (Fin N)) (L : Edges) (Y : Table) (t : Secret k) : Table :=
  fun l ↦ if l ∈ L then graphTable k U (fun _ ↦ true) t l else Y l

def independentOn (U : Finset (Fin N)) (L : Edges) :=
  ∀ l ∈ L, l.val.1 ∉ U ∨ l.val.2 ∉ U

omit [NeZero u] in
theorem mixed_affine (U : Finset (Fin N)) (L : Edges) (Y : Table) (s : Secret k)
    (X : PairRows) (h : independentOn k U L) :
    mixedView k L Y s X =
      respond k (fun _ ↦ mixedTable k U L Y (maskOff k U s)) s (deletePair k s X) := by
  apply Prod.ext
  · rfl
  funext l
  apply Prod.ext
  · rfl
  by_cases hl : l ∈ L
  · by_cases ha : l.val.1 ∈ U
    · have hb := (h l hl).resolve_left (not_not.mpr ha)
      cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
        simp [mixedView,upperTranslate,mixedEntry,respond,planValue,mixedTable,graphTable,hl,ha,hb,
          productBit,maskOff,dotProduct_single,binaryEmbed,h1,h2]
    cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
      simp [mixedView,upperTranslate,mixedEntry,respond,planValue,mixedTable,graphTable,hl,ha,
        productBit,maskOff,dotProduct_single,binaryEmbed,h1,h2]
  simp [mixedView,upperTranslate,mixedEntry,respond,planValue,mixedTable,hl,entryValue]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
