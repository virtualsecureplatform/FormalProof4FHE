import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockCarry

/-! # Restricting the recovery experiment to active rows and coordinates -/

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

namespace Blur


def confined (B : PairMasks) (s : Secret k) (e : Edge k → ℤ) :=
  (∀ i, ¬inBlock k i → s i = false) ∧
  (∀ j, ¬onBlock k j → B.1 j = 0 ∧ B.2 j = 0 ∧ e j = 0) ∧
  (∀ j i, ¬inBlock k i → B.1 j i = 0 ∧ B.2 j i = 0)

def blockGood (g : (PairRows) → Secret k) (b : ℕ) (A : PairMasks) :=
  ∀ (B : PairMasks) (s : Secret k) (e : Edge k → ℤ), confined k B s e →
    (∀ j i, across k j → inBlock k i → B.1 j i = A.1 j i) →
    (∀ j, (e j).natAbs ≤ b) → g (carryView k B s e) = s

noncomputable def blockRisk (g : (PairRows) → Secret k) (b : ℕ) :=
  𝔼 A, if blockGood k g b A then (0:ℝ) else 1

noncomputable def patch (C A : PairMasks) : PairMasks :=
  (fun j i ↦ if inBlock k i then A.1 j i else C.1 j i,A.2)

noncomputable def fillColumns (C : PairMasks) (X : PairRows) : PairRows :=
  (fun j ↦ ((fun i ↦ if inBlock k i then (X.1 j).1 i else C.1 j i),(X.1 j).2),X.2)

theorem fill_carry (C B : PairMasks) (s : Secret k) (e : Edge k → ℤ)
    (h : confined k B s e) :
    fillColumns k C (carryView k B s e) = carryView k (patch k C B) s e := by
  have he (j : Edge k) : plainSum k ((patch k C B).1 j) s = plainSum k (B.1 j) s := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : inBlock k i
    · simp [patch,hi]
    simp [h.1 i hi]
  simp only [fillColumns,carryView,he]
  rfl

theorem active_good (g : (PairRows) → Secret k) (p : Picks k)
    (hp : ∀ j, across k (p j)) (b : ℕ) (C A : PairMasks)
    (h : allCarry k g p b (patch k C A)) :
    blockGood k (g ∘ fillColumns k C) b A := by
  intro B s e hs ha he
  rw [Function.comp_apply,fill_carry k C B s e hs]
  apply h _ _ s e he
  intro j
  funext i
  by_cases hi : inBlock k i
  · simp [patch,hi,ha _ _ (hp j) hi]
  simp [patch,hi]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
