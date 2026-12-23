import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyCover

/-! # An exact identity for a single erased product -/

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

def fixedView (L : Edges) (Y : Table) (l : Edge k) (s : Secret k) (X : PairRows) (c : Bool) :=
  mixedView k (L \ {l}) (Function.update Y l (0, if c then 1 else 0)) s X

omit [NeZero u] in
theorem fixed_affine (L : Edges) (Y : Table) (l : Edge k) (s : Secret k) (X : PairRows)
    (y : (Fin N → Z) × Z) (c : Bool)
    (h : entryValue k s y = if c then 1 else 0) :
    mixedView k (L \ {l}) (Function.update Y l y) s X = fixedView k L Y l s X c := by
  unfold fixedView mixedView
  apply congrArg (upperTranslate k _)
  funext r
  by_cases hr : r = l
  · subst r
    simp only [mixedEntry,Finset.mem_sdiff,Finset.mem_singleton,not_true_eq_false,
      and_false,ite_false,Function.update_self,h]
    simp [entryValue]
  simp [mixedEntry,hr]

omit [NeZero u] in
theorem fixed_product (L : Edges) (Y : Table) (l : Edge k) (hl : l ∈ L)
    (s : Secret k) (X : PairRows) :
    mixedView k L Y s X = fixedView k L Y l s X (s l.val.1 && s l.val.2) := by
  unfold fixedView mixedView
  apply congrArg (upperTranslate k _)
  funext r
  by_cases hr : r = l
  · subst r
    cases ha : s l.val.1 <;> cases hb : s l.val.2 <;>
      simp [mixedEntry,hl,entryValue,productBit,binaryEmbed,ha,hb]
  simp [mixedEntry,hr]

private theorem xor_gap (f : Bool → Bool) (x y t : Bool) :
    let P := fun a b ↦ flag (f a = b)
    (P false (t ^^ y) - P true (t ^^ y)) -
      (P false ((t ^^ y) ^^ x) - P true ((t ^^ y) ^^ x)) =
      2 * ((P (x && y) t - P false t) + (P (x && y) t - P x t)) := by
  cases x <;> cases y <;> cases t <;> cases h0 : f false <;> cases h1 : f true <;>
    norm_num [flag,h0,h1]

def extraParity (v : Secret k) (l : Edge k) (both : Bool) (s : Secret k) :=
  (trialEven k s v ^^ s l.val.2) ^^ (both && s l.val.1)

omit [NeZero u] in
theorem row_difference (L : Edges) (Y : Table) (l : Edge k) (hl : l ∈ L)
    (s : Secret k) (X : PairRows) (v : Secret k) (g : (PairRows) → Bool) :
    let P := fun c b ↦ flag (g (fixedView k L Y l s X c) = extraParity k v l b s)
    let H := flag (g (mixedView k L Y s X) = trialEven k s v)
    let A := fun y ↦ flag (g (mixedView k (L \ {l}) (Function.update Y l y) s X) = trialEven k s v)
    (P false false - P true false) - (P false true - P true true) =
      2 * ((H - A 0) + (H - A (Pi.single l.val.1 (-1),0))) := by
  have h0 := fixed_affine k L Y l s X 0 false (by simp [entryValue])
  have hx := fixed_affine k L Y l s X (Pi.single l.val.1 (-1),0) (s l.val.1)
    (by cases h : s l.val.1 <;> simp [entryValue,dotProduct_single,binaryEmbed,h])
  simpa only [h0,hx,fixed_product k L Y l hl,extraParity,Bool.false_and,Bool.true_and,
    Bool.xor_false] using xor_gap (fun c ↦ g (fixedView k L Y l s X c))
      (s l.val.1) (s l.val.2) (trialEven k s v)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
