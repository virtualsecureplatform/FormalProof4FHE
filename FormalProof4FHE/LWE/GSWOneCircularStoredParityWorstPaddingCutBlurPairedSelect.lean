import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedColors

/-! # Matching within color classes -/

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

theorem select (S : Finset (Fin N)) (c : Fin N → Fin n) (r : ℕ) (h : 2*r+n ≤ S.card) :
    ∃ p : Pairing k, p.left.card = r ∧ p.right.card = r ∧ zone k p ⊆ S ∧ same k p c := by
  induction r with
  | zero =>
    refine ⟨⟨∅,∅,by simp,Equiv.refl _,fun _ ↦ by simp⟩,rfl,rfl,?_,?_⟩
    · simp [zone]
    · simp [same]
  | succ r ih =>
    obtain ⟨p,hl,hr,hs,hc⟩ := ih (by omega)
    have hm : n < (S \ zone k p).card := by
      rw [Finset.card_sdiff_of_subset hs,zone,Finset.card_union_of_disjoint p.sep,hl,hr]
      omega
    obtain ⟨x,hx,y,hy,hne,he⟩ := duplicate k _ c hm
    obtain ⟨hxs,hx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hys,hy⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨q,ql,qr,hq⟩ := grow k p c hc x y hx hy hne he
    have hxl : x ∉ p.left := fun H ↦ hx (Finset.mem_union_left _ H)
    have hyr : y ∉ p.right := fun H ↦ hy (Finset.mem_union_right _ H)
    refine ⟨q,by rw [ql,Finset.card_insert_of_notMem hxl,hl],
      by rw [qr,Finset.card_insert_of_notMem hyr,hr],?_,hq⟩
    rw [zone,ql,qr]
    exact Finset.union_subset (Finset.insert_subset hxs (Finset.subset_union_left.trans hs))
      (Finset.insert_subset hys (Finset.subset_union_right.trans hs))

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
