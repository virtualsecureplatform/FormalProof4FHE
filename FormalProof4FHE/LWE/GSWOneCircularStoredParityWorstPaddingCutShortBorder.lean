import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortCoarse

/-! # Counting the masks near a carry boundary -/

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

theorem coarse_exact (d b : ℕ) (hd : 0 < d) (A : PairMasks) (s : Secret k)
    (e : Edge k → ℤ) (he : ∀ j, (e j).natAbs ≤ b)
    (ha : ¬carryBorder k (N*d+b) A s) :
    coarseView k d A s e = carryView k A s e := by
  apply Prod.ext
  · rfl
  funext j
  have hs := stable_quotient (u := u) (plainSum k (A.1 j) s) (r := N*d+b)
    (h := fun i h ↦ ha ⟨j,i,h⟩)
  have h₁ := coarse_bounds k d hd (A.1 j) s
  have h₂ := he j
  have hx := hs (coarseSum k d (A.1 j) s) (by omega)
  have hy := hs (plainSum k (A.1 j) s + e j) (by omega)
  simp only [coarseView,carryView,hx,hy]

def pivotShift (i : Fin N) (z : ZMod u) : PairMasks :=
  (fun _ ↦ Pi.single i z,0)

theorem pivot_plain (i : Fin N) (s : Secret k) (hi : s i = true) (A : PairMasks)
    (j : Edge k) (z : ZMod u) :
    (plainSum k ((A + pivotShift k i z).1 j) s : ZMod u) =
      (plainSum k (A.1 j) s : ZMod u) + z := by
  rw [plain_sum_dot,plain_sum_dot]
  change dotProduct (binaryEmbed s) (A.1 j + Pi.single i z) = _
  simp [dotProduct_add,binaryEmbed,hi]

theorem pivot_count (i : Fin N) (s : Secret k) (hi : s i = true) (A : PairMasks)
    (r : ℕ) :
    (𝔼 z : ZMod u, flag (carryBorder k r (A + pivotShift k i z) s)) ≤
      (E₀:ℝ)*(2*r+1)/u := by
  let g : Edge k × Fin (2*r+1) → ZMod u := fun a ↦
    (a.2.val : ZMod u) - r - (plainSum k (A.1 a.1) s : ZMod u)
  have hs : (Finset.univ.filter fun z ↦ carryBorder k r (A + pivotShift k i z) s) ⊆
      Finset.univ.image g := by
    intro z hz
    obtain ⟨j,a,h⟩ := (Finset.mem_filter.mp hz).2
    rw [pivot_plain k i s hi] at h
    refine Finset.mem_image.mpr ⟨(j,a),Finset.mem_univ _,?_⟩
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  unfold flag
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)) ?_
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
