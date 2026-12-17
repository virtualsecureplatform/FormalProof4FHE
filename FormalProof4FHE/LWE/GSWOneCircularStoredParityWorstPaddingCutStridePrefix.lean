import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideAgree

/-! # The randomized trial factors through residues of the challenge row -/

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


omit [NeZero u] in
theorem stride_blind_add (j : Edge k) (a : Z) (V W : (Fin N → Z) × Z) (X : PairRows) :
    strideBlind k j a V (strideBlind k j a W X) = strideBlind k j a (W+V) X := by
  apply Prod.ext
  · rfl
  funext i
  by_cases hi : i = j
  · subst i
    apply Prod.ext
    · funext t
      simp [strideBlind,changeUpper,stridePad,mul_add,add_assoc]
    simp [strideBlind,changeUpper,stridePad,mul_add,add_assoc]
  simp [strideBlind,changeUpper,stridePad,hi]

def samePrefix (j : Edge k) (a : Z) (X Y : PairRows) :=
  X.1 = Y.1 ∧ (∀ i, i ≠ j → X.2 i = Y.2 i) ∧
    (∀ t, a ∣ (Y.2 j).1 t - (X.2 j).1 t) ∧ a ∣ (Y.2 j).2 - (X.2 j).2

omit [NeZero u] in
theorem same_prefix_pad (j : Edge k) (a : Z) (X Y : PairRows)
    (h : samePrefix k j a X Y) : ∃ W, strideBlind k j a W X = Y := by
  obtain ⟨hl,ho,hm,z,hz⟩ := h
  choose v hv using hm
  refine ⟨(v,z),Prod.ext hl ?_⟩
  funext i
  by_cases hi : i = j
  · subst i
    apply Prod.ext
    · funext t
      simp [strideBlind,changeUpper,stridePad,← hv]
    simp [strideBlind,changeUpper,stridePad,← hz]
  simp [strideBlind,changeUpper,stridePad,hi,ho i hi]

omit [NeZero u] in
theorem stride_blind_law (j : Edge k) (a : Z) (X Y : PairRows)
    (h : samePrefix k j a X Y) (G : (PairRows) → ℝ) :
    (𝔼 V, G (strideBlind k j a V X)) = 𝔼 V, G (strideBlind k j a V Y) := by
  obtain ⟨W,rfl⟩ := same_prefix_pad k j a X Y h
  symm
  apply Fintype.expect_equiv (Equiv.addLeft W)
  intro V
  rw [stride_blind_add]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
