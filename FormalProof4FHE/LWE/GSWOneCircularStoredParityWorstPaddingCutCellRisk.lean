import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDummySecurity

/-! # Robust acceptance at exact subset sums with a fixed second body -/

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

def unreliable (h : Room) (o : Fin n) (F : Plans) (s : Secret l) (A : Pad l)
    (c : Err) (x : Vec) :=
  ∃ b : Err, (∀ j, label (b j) = label ((binaryEmbed s ᵥ* A) j)) ∧
    miss k h o F s (pair o A b c) x

noncomputable def exactLoss (h : Room) (o : Fin n) (F : Plans) (s : Secret l) (A : Pad l) :=
  𝔼 c, 𝔼 x, flag (unreliable k h o F s A c x)

noncomputable def hazard (s : Secret l) (A : Pad l) :=
  ∑ j, flag (boundary ((binaryEmbed s ᵥ* A) j))

theorem hazard_le (hl : 1 ≤ l) (s : Secret l) : (𝔼 A, hazard s A) ≤ roundingCost l := by
  unfold hazard
  rw [Finset.expect_sum_comm]
  simpa only [roundingCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    using! Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ column hl s i)

theorem failure_le (hl : 1 ≤ l) (h : Room) (o : Fin n) (F : Plans)
    (s : Secret l) (A : Pad l) (e : Err) (he : ∀ i, (mag (e i)).natAbs ≤ radius l)
    (c : Err) (x : Vec) :
    flag (miss k h o F s (pair o A (observation s A e).2 c) x) ≤
      flag (unreliable k h o F s A c x) + hazard s A := by
  have hn (i) (_ : i ∈ Finset.univ) :
      0 ≤ flag (boundary ((binaryEmbed s ᵥ* A) i)) := by
    unfold flag
    split <;> norm_num
  by_cases hx : ∃ i, boundary ((binaryEmbed s ᵥ* A) i)
  · obtain ⟨i,hi⟩ := hx
    have hu : 1 ≤ hazard s A := by
      simpa only [hazard,flag,ite_eq_left hi] using Finset.single_le_sum hn (Finset.mem_univ i)
    refine le_trans (b := (1:ℝ)) ?_ (hu.trans (le_add_of_nonneg_left ?_))
    all_goals unfold flag; split <;> norm_num
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg hn))
  have ht : miss k h o F s (pair o A (observation s A e).2 c) x →
      unreliable k h o F s A c x :=
    fun hm ↦ ⟨(observation s A e).2,fun i ↦ stable hl _ _ (he i) (fun hi ↦ hx ⟨i,hi⟩),hm⟩
  unfold flag
  split_ifs <;> first | norm_num1; done | grind

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
