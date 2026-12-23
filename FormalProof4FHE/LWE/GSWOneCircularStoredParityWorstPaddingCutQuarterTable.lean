import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberObstruction

/-! # One exceptional corner per affine Boolean product -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

def bit (x : Bool) : Z := if x then 1 else 0

def change (a b e : Bool) : Z :=
  if e then (if a = b then -1 else 1) else 0

def target (a b e : Bool) : Z := bit k a * bit k b + change k a b e

def exceptional (r : Bool × Bool) (a b : Bool) := decide (r = (a,b))

def line (r : Bool × Bool) (a b : Bool) : Z :=
  bit k a * bit k (!r.2) + bit k b * bit k (!r.1) - bit k (!r.1) * bit k (!r.2)

theorem three (r : Bool × Bool) (a b : Bool) :
    target k a b (exceptional r a b) = line k r a b := by
  rcases r with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [target,bit,change,exceptional,line]

def twist (a b : Bool) (r : Bool × Bool) := (a ^^ r.1,b ^^ r.2)

theorem twice (a b : Bool) : Function.Involutive (twist a b) := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem hit (r : Bool × Bool) (a b : Bool) :
    decide (twist a b r = (false,false)) = exceptional r a b := by
  rcases r with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

noncomputable def clique (U : Vertices) : Edges := Finset.univ.filter (insidePair k U)

def sample (S : Edges) (h : Pattern) (r : Tape) : Pattern :=
  fun j ↦ if j ∈ S then decide (r j = (false,false)) else h j

def move (s : Secret k) (h : Pattern) (X : PairRows) :=
  upperTranslate k X (fun j ↦ change k (s j.val.1) (s j.val.2) (h j))

omit [NeZero u] in
theorem unchanged (s : Secret k) (X : PairRows) :
    move k s (fun _ ↦ false) X = X := by
  simp [move,upperTranslate,change]

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
