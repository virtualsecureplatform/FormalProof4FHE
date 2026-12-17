import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinSecurity

/-! # Genuine quadratic terms incident to the recorded coordinates -/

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

local notation "Pad" => Edge k → Fin N → Z
local notation "Pins" => Fin N → Bool

def fixedPins (p : Fin m → Fin N) : PinPartition k (Fin m → Bool) m where
  index := readPins k p
  locations := fun _ ↦ p
  value := id
  matches_iff := fun _ _ ↦ eq_comm

def touchesPins (p : Fin m → Fin N) (j : Edge k) :=
  (∃ a, p a = j.val.1) ∨ (∃ a, p a = j.val.2)

noncomputable def spokeRow (p : Fin m → Fin N) (v : Fin m → Bool) (j : Edge k) :
    (Fin N → Z) × Z :=
  if h : ∃ a, p a = j.val.1 then
    (Pi.single j.val.2 (if v h.choose then -1 else 0),0)
  else if h : ∃ a, p a = j.val.2 then
    (Pi.single j.val.1 (if v h.choose then -1 else 0),0)
  else (0,0)

theorem spoke_value (p : Fin m → Fin N) (s : Secret k) (j : Edge k) :
    let Y := spokeRow k p (readPins k p s) j
    Y.2 - dotProduct (binaryEmbed s) Y.1 =
      if touchesPins k p j then productBit k s j else 0 := by
  unfold spokeRow touchesPins
  by_cases h : ∃ a, p a = j.val.1
  · rw [dite_eq_left h,ite_eq_left (Or.inl h)]
    simp only [dotProduct_single,readPins,Function.comp_apply,h.choose_spec]
    cases ha : s j.val.1 <;> cases hb : s j.val.2 <;> simp [binaryEmbed,productBit,ha,hb]
  rw [dite_eq_right h]
  by_cases h' : ∃ a, p a = j.val.2
  · rw [dite_eq_left h',ite_eq_left (Or.inr h')]
    simp only [dotProduct_single,readPins,Function.comp_apply,h'.choose_spec]
    cases ha : s j.val.1 <;> cases hb : s j.val.2 <;> simp [binaryEmbed,productBit,ha,hb]
  simp [h,h']

noncomputable def spokeBase (p : Fin m → Fin N) (s : Secret k) (X : PairRows) : PairRows :=
  respond k (fun _ ↦ spokeRow k p (readPins k p s)) s (deletePair k s X)

noncomputable def othersPattern (p : Fin m → Fin N) (s : Secret k) (j : Edge k) : Bool :=
  if touchesPins k p j then false else productPattern k s j

omit [NeZero u] in
theorem spoke_restore (p : Fin m → Fin N) (s : Secret k) (X : PairRows) :
    bumpBody k (spokeBase k p s X) (othersPattern k p s) = X := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  have hv := spoke_value k p s j
  dsimp only at hv
  simp only [bumpBody,upperTranslate,spokeBase,respond,planValue,deletePair,hv,othersPattern]
  by_cases h : touchesPins k p j
  · simp [h]
  cases ha : s j.val.1 <;> cases hb : s j.val.2 <;>
    simp [h,productBit,binaryEmbed,productPattern,ha,hb]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
