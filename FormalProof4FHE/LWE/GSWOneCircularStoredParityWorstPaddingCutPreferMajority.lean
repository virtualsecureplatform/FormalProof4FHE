import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferSecurity

/-! # Compile an ordinary weighted majority into a score for a bit flip -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


def changeBit (o : Fin N) : Equiv.Perm (Secret k) :=
  let F : Secret k → Secret k := fun s i ↦ if i = o then !(s i) else s i
  have h : Function.Involutive F := by
    intro s
    funext i
    by_cases hi : i = o <;> simp [F,hi]
  ⟨F,F,h,h⟩

theorem exterior_bit (o : Fin N) (U : Finset (Fin N)) (ho : o ∉ U) :
    Exterior k U (changeBit k o) := by
  constructor
  · intro s i hi
    have hn : i ≠ o := by rintro rfl; contradiction
    simp [changeBit,hn]
  intro s
  funext i
  by_cases hi : i = o <;> simp [changeBit,maskOff,hi,ho]

structure Majority (o : Fin N) (budget : ℕ) where
  count : ℕ
  U : Fin count → Finset (Fin N)
  card : ∀ j, (U j).card = hiddenSize k
  omitBit : ∀ j, o ∉ U j
  test : Fin count → (Tr) → Bool
  built : ∀ j, Builds (Src) {test j} budget
  w : Fin count → ℝ
  pos : ∀ j, 0 ≤ w j

noncomputable def toPanel (o : Fin N) (c : Majority k o n) : Panel k (n+1) where
  count := c.count
  w := c.w
  pos := c.pos
  v j := ⟨c.U j, fun t Y ↦ decide (c.test j Y = t o),c.card j,fun t ↦ by
    exact combine (c.built j) (Builds.constant _ (t o)) (fun x y ↦ decide (x = y))⟩

noncomputable def tally (o : Fin N) (c : Majority k o n) (b : Bool) (Y : Tr) :=
  ∑ j, c.w j * flag (c.test j Y = b)

theorem tally_rating (o : Fin N) (c : Majority k o n)
    (h : ∀ j, Invariant k (c.U j) (c.test j)) (s : Secret k) (Y : Tr) :
    rating k (toPanel k o c) s Y = tally k o c (s o) Y := by
  unfold rating tally
  apply Finset.sum_congr rfl
  intro j _
  let a := canonical k (c.U j)
  have he := h j _ _ (move_visible k a (secretOffset k a s) Y)
  change c.w j * flag (decide (c.test j (move k a (secretOffset k a s) Y) =
    maskOff k (c.U j) s o) = true) = _
  rw [he,decide_eq_true_eq]
  simp [maskOff,c.omitBit j]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
