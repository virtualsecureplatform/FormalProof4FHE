import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltySelection

/-! # Four affine substitutions that change only one input assignment -/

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

def cornerRow (l : Edge k) (a b : Bool) : (Fin N → Z) × Z :=
  if a then
    if b then (0,0) else (Pi.single l.val.1 (-1),0)
  else
    if b then (Pi.single l.val.2 (-1),0)
    else (Pi.single l.val.1 (-1) + Pi.single l.val.2 (-1),-1)

def cornerDelta (l : Edge k) (a b : Bool) (s : Secret k) : Z :=
  if s l.val.1 = a ∧ s l.val.2 = b then (if a = b then -1 else 1) else 0

theorem corner_value (l : Edge k) (a b : Bool) (s : Secret k) :
    entryValue k s (cornerRow k l a b) = productBit k s l + cornerDelta k l a b s := by
  cases a <;> cases b <;> cases h : s l.val.1 <;> cases h' : s l.val.2 <;>
    simp [entryValue,cornerRow,productBit,cornerDelta,dotProduct_add,dotProduct_single,
      binaryEmbed,h,h']

omit [NeZero u] in
theorem corner_view (L : Edges) (Y : Table) (l : Edge k) (hl : l ∈ L)
    (a b : Bool) (s : Secret k) (X : PairRows) :
    mixedView k (L \ {l}) (Function.update Y l (cornerRow k l a b)) s X =
      upperTranslate k (mixedView k L Y s X) (Pi.single l (cornerDelta k l a b s)) := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  by_cases h : j = l
  · subst j
    simp [mixedView,upperTranslate,mixedEntry,hl,corner_value,add_assoc]
  simp [mixedView,upperTranslate,mixedEntry,h,Function.update_of_ne,Pi.single_eq_of_ne]

noncomputable def cornerHit (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (l : Edge k) (a b : Bool) :=
  𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      flag (g (upperTranslate k (mixedView k L Y s (coarseView k (coarseUnit k) A s
        (integerBox k (rootRadius k) x))) (Pi.single l (cornerDelta k l a b s))) =
          trialEven k s v)

theorem corner_drop (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (hc : charges k L Y v g) (l : Edge k) (hl : l ∈ L) (a b : Bool) :
    edgePrice k ≤ mixedHit k L Y v g - cornerHit k L Y v g l a b := by
  have h := hc {l} (Finset.singleton_subset_iff.mpr hl) (Function.update Y l (cornerRow k l a b))
  simpa only [Finset.card_singleton,Nat.cast_one,mul_one,mixedHit,
    corner_view k L Y l hl,cornerHit] using h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
