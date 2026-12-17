import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellRotate

/-! # Balanced permutations of both candidate bodies -/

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


def permute (hl : 1 ≤ l) (o : Fin n) (d : Seed) (Y : Batch l) :=
  pair o Y.1 (spin hl d Y.2) (spin hl d (Y.2 - Y.1 o))

theorem permute_pair (hl : 1 ≤ l) (o : Fin n) (d : Seed) (A : Pad l) (b c : Err) :
    permute hl o d (pair o A b c) = pair o A (spin hl d b) (spin hl d c) := by
  have he : (pair o A b c).2 - (pair o A b c).1 o = c := by
    funext j
    simp [pair,put]
  rw [permute,he]
  refine Prod.ext ?_ rfl
  ext i j
  by_cases hi : i = o <;> simp [pair,put,hi]

def plan (hl : 1 ≤ l) (o : Fin n) (F : Plans) (d : Seed) (x : Vec) : Trial k l where
  accept := (F x).accept ∘ permute hl o d
  answer := (F x).answer ∘ permute hl o d

theorem preserves (hl : 1 ≤ l) (h : Room) (o : Fin n) (F : Plans) (d : Seed)
    (hc : complementary k h o F) : complementary k h o (plan k hl o F d) := by
  intro A b c x
  simp only [plan,Function.comp_apply,permute_pair]
  exact hc A _ _ x

theorem unchanged (hl : 1 ≤ l) (o : Fin n) (F : Plans) (d : Seed) :
    density k o (plan k hl o F d) = density k o F := by
  simp only [density,plan,Function.comp_apply,permute_pair]
  apply Finset.expect_congr rfl
  intro A _
  refine Fintype.expect_equiv (spin hl d) _ _ ?_
  intro b
  exact Fintype.expect_equiv (spin hl d) _ _ (fun _ ↦ rfl)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
