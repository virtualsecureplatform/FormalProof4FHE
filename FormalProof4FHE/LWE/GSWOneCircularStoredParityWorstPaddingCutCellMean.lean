import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellBatch

/-! # Uniform completions of the exact labels -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)


local notation "r" => radius l
local notation "U" => ZMod (radius l * radius l)
local notation "Seed" => Fin (count l) → U
attribute [local instance] Rounded.base


noncomputable def mean (h : Room) (o : Fin n) (F : Plans) (s : Secret l) (A : Pad l) (b : Err) :=
  𝔼 d : Seed, 𝔼 c, 𝔼 x, flag (miss k h o F s (pair o A (fun j ↦ fill (b j) (d j)) c) x)

theorem complete (hl : 1 ≤ l) (h : Room) (o : Fin n) (F : Plans) (s : Secret l)
    (A : Pad l) (b : Err) :
    (𝔼 d, 𝔼 c, 𝔼 x, flag (miss k h o (plan k hl o F d) s (pair o A b c) x)) =
      mean k h o F s A b := by
  unfold mean
  refine Fintype.expect_equiv (Equiv.addLeft (fun j ↦ Rounded.low hl (b j + r))) _ _ ?_
  intro d
  refine Fintype.expect_equiv (spin hl d) _ _ ?_
  intro c
  have he : spin hl d b = fun j ↦ fill (b j) (Rounded.low hl (b j + r) + d j) :=
    funext (fun j ↦ rotate_eq hl (d j) (b j))
  simp only [miss,joint,reverse,plan,Function.comp_apply,permute_pair,he,Equiv.coe_addLeft,Pi.add_apply]

theorem mean_le (hl : 1 ≤ l) (h : Room) (o : Fin n) (F : Plans) (s : Secret l)
    (A : Pad l) (e : Err) (he : ∀ i, (mag (e i)).natAbs ≤ r) :
    mean k h o F s A (observation s A e).2 ≤
      mean k h o F s A (binaryEmbed s ᵥ* A) + hazard s A := by
  have hn (i) (_ : i ∈ Finset.univ) :
      0 ≤ flag (boundary ((binaryEmbed s ᵥ* A) i)) := by
    unfold flag
    split <;> norm_num
  by_cases hx : ∃ i, boundary ((binaryEmbed s ᵥ* A) i)
  · obtain ⟨i,hi⟩ := hx
    have hu : 1 ≤ hazard s A := by
      simpa only [hazard,flag,ite_eq_left hi] using Finset.single_le_sum hn (Finset.mem_univ i)
    refine le_trans (b := (1:ℝ)) ?_ (hu.trans (le_add_of_nonneg_left ?_))
    · unfold mean
      apply Finset.expect_le Finset.univ_nonempty; intro _ _
      apply Finset.expect_le Finset.univ_nonempty; intro _ _
      apply Finset.expect_le Finset.univ_nonempty; intro _ _
      unfold flag
      split <;> norm_num
    · unfold mean
      apply Finset.le_expect Finset.univ_nonempty; intro _ _
      apply Finset.le_expect Finset.univ_nonempty; intro _ _
      apply Finset.le_expect Finset.univ_nonempty; intro _ _
      unfold flag
      split <;> norm_num
  have ht (d : Seed) : (fun j ↦ fill ((observation s A e).2 j) (d j)) =
      fun j ↦ fill ((binaryEmbed s ᵥ* A) j) (d j) := by
    funext j
    unfold fill
    rw [show label ((observation s A e).2 j) = label ((binaryEmbed s ᵥ* A) j) from
      stable hl _ _ (he j) (fun hj ↦ hx ⟨j,hj⟩)]
  simp only [mean,ht]
  exact le_add_of_nonneg_right (Finset.sum_nonneg hn)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
