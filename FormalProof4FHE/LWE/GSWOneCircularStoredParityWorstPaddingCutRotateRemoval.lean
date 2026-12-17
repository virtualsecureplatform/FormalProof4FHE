import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateThreshold

/-! # Removing one retained product by rotating a public score -/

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
local notation "Scores" => (PairRows) → ℝ


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

theorem erase_entry (L : Edges) (Y : Table) (s : Secret k) (l : Edge k) (hl : l ∈ L) :
    mixedEntry k L Y s + Pi.single l ((-1 : Z) * productBit k s l) = mixedEntry k (L \ {l}) (Function.update Y l 0) s := by
  funext r
  by_cases h : r = l
  · subst r
    simp [mixedEntry,hl,entryValue]
  simp [mixedEntry,h,Pi.single_eq_of_ne]

omit [NeZero u] in
theorem mixed_frame (L : Edges) (Y : Table) (d : ℕ) (A : ShortMasks k u) (B : High)
    (s : Secret k) (e : Edge k → ℤ) :
    mixedView k L Y s (coarseView k d (A,B) s e) =
      frame k (carryView k (A,0) s e).1 s (coarseBase k d A s + mixedEntry k L Y s) B := by
  unfold mixedView
  rw [delete_frame]
  simp [upperTranslate,frame,add_assoc]

theorem rotate_erase (L : Edges) (Y : Table) (l : Edge k) (hl : l ∈ L)
    (d : ℕ) (s : Secret k) (e : Edge k → ℤ) (F : Scores) :
    (𝔼 A : PairMasks, rotateRow k l (-1) F (mixedView k L Y s (coarseView k d A s e))) =
      𝔼 A : PairMasks, F (mixedView k (L \ {l}) (Function.update Y l 0) s
        (coarseView k d A s e)) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro A _
  simp only [mixed_frame]
  have h := rotate_mean k (carryView k (A,0) s e).1 s
    (coarseBase k d A s + mixedEntry k L Y s) l (-1) F
  rw [add_assoc,erase_entry k L Y s l hl] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
