import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideMean

/-! # Telescoping over individual unit changes of high bodies -/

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

local notation "Offsets" => Edge k → ℕ

theorem walk_offsets (F : (Offsets) → ℝ) (δ : ℝ)
    (h : ∀ z j, F z ≤ F (z + Pi.single j 1) + δ)
    (z : Offsets) : F 0 ≤ F z + ((∑ j, z j : ℕ) : ℝ)*δ := by
  generalize ht : (∑ j, z j) = t
  induction t using Nat.strong_induction_on generalizing z with
  | ind t ih =>
    by_cases hz : z = 0
    · subst z
      simp at ht
      simp [← ht]
    have he : ∃ j, z j ≠ 0 := by
      by_contra! hn
      exact hz (funext hn)
    obtain ⟨j,hj⟩ := he
    let y := z - Pi.single j 1
    have hy : z = y + Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [y]
        omega
      simp [y,Pi.single_eq_of_ne hi]
    have hs : (∑ i, y i) + 1 = t := by
      rw [hy] at ht
      simpa [Finset.sum_add_distrib,Pi.single_apply] using ht
    have hm := ih (∑ i, y i) (by omega) y rfl
    have hh := h y j
    rw [← hy] at hh
    rw [← hs,Nat.cast_add,Nat.cast_one]
    linarith only [hm,hh]

omit [NeZero u] in
theorem slide_zero : slide k (u := u) 0 = id := by
  funext X
  simp [slide,changeUpper,offsetTable]

omit [NeZero u] in
theorem slide_add (y z : Offsets) :
    slide k (u := u) (y+z) = slide k y ∘ slide k z := by
  funext X
  simp [slide,changeUpper,offsetTable,add_assoc,add_comm]

theorem slide_bound (f : (PairRows) → Bool) (d b r : ℕ) (hr : 2*E₀ ≤ r)
    (c δ : ℝ) (hd : 0 ≤ δ)
    (hc : ∀ z : Offsets, affineAccept k (fun _ ↦ offsetTable k z) f d b ≤ c)
    (h : ∀ (z : Offsets) (j : Edge k), genuineYes k (f ∘ slide k z) d b ≤
      genuineYes k ((f ∘ slide k z) ∘ slide k (Pi.single j 1)) d b + δ) :
    genuineYes k f d b ≤ 2*c + ((E₀ * (2*r) : ℕ) : ℝ)*δ := by
  refine le_trans ?_ (add_le_add (slide_upper k r hr f d b c hc) le_rfl)
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*r+1)))
    (((E₀ * (2*r) : ℕ) : ℝ)*δ),← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro x _
  have ht := walk_offsets k (fun z ↦ genuineYes k (f ∘ slide k z) d b) δ
    (fun z j ↦ by rw [slide_add]; exact h z j) (fun j ↦ (x j).val)
  rw [slide_zero,Function.comp_id] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hd))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ Nat.le_of_lt_succ (x j).isLt)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
