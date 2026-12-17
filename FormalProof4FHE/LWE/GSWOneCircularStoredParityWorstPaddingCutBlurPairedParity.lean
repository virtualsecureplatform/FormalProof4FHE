import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedLeak

/-! # Parity information retained by the paired representation -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

def parities (c : Fin N → Fin n) (s : Secret k) : Fin n → ZMod 2 :=
  fun j ↦ ∑ i, if c i = j then if s i then (1 : ZMod 2) else 0 else 0

theorem parity_hint (p : Pairing k) (c : Fin N → Fin n) (hc : same k p c) (s t : Secret k) :
    parities k c (flip k (hint k p s) t) = parities k c (flip k s t) := by
  funext j
  unfold parities
  conv_lhs => rw [fold_pair k p]
  conv_rhs => rw [fold_pair k p]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi'
    have hr := (p.link i).mpr hi'
    have hn := Finset.disjoint_right.mp p.sep hr
    by_cases hj : c (p.next i) = j
    · simp [hint,shear,maskOff,hi',hr,hn,flip,hc i hi',hj]
      cases s i <;> cases s (p.next i) <;> cases t i <;> cases t (p.next i) <;> decide
    simp [hc i hi',hj]
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [Finset.mem_compl,Finset.mem_union,not_or] at hi'
  simp [flip,hint,maskOff,shear,hi'.1,hi'.2]

theorem secret_hint (p : Pairing k) (c : Fin N → Fin n) (hc : same k p c) (s : Secret k) :
    parities k c (hint k p s) = parities k c s := by
  have he (x : Secret k) : flip k x (fun _ ↦ false) = x := by funext i; simp [flip]
  simpa only [he] using parity_hint k p c hc s (fun _ ↦ false)

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
