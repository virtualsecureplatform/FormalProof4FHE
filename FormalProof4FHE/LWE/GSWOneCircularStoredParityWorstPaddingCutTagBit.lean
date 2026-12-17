import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellLimit

/-! # An unbiased public bit of the helper body -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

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

def index (l : ℕ) : Fin (count l) :=
  ⟨0,by unfold count errorCount publicSamples; omega⟩

def mark (b : Err) := (word (width l) (b (index l))).getLsbD 0

theorem flip (b : Err) : mark (b + 1) = !mark b := by
  have hw : 0 < width l := by unfold width scale; positivity
  have hh : modulus l = 2^width l := by unfold modulus width; rfl
  have hq : 1 < modulus l := by rw [hh]; exact Nat.one_lt_two_pow hw.ne'
  simp only [mark,Pi.add_apply,Pi.one_apply,word_add hh,BitVec.getLsbD_add hw,
    BitVec.carry_zero,Bool.xor_false]
  rw [show (word (width l) (1:R)).getLsbD 0 = true by
    rw [word,BitVec.getLsbD_ofNat,decide_eq_true hw,Bool.true_and,
      show (1:R).val = 1 by simpa using ZMod.val_natCast_of_lt hq]; rfl]
  simp

def different (b c : Err) := mark b ^^ mark c

theorem half (b : Err) : (𝔼 c, flag (different b c = true)) = 1/2 := by
  let P := fun c ↦ flag (different b c = true)
  have hs : (𝔼 c, P (c+1)) = 𝔼 c, P c :=
    Fintype.expect_equiv (Equiv.addRight 1) _ _ (fun _ ↦ rfl)
  have he : (𝔼 c, P (c+1)) + (𝔼 c, P c) = 1 := by
    rw [← Finset.expect_add_distrib,← Finset.expect_const (ι := Err) Finset.univ_nonempty (1:ℝ)]
    apply Finset.expect_congr rfl
    intro c _
    unfold P different
    rw [flip]
    cases mark b <;> cases mark c <;> norm_num [flag]
  rw [hs] at he
  change (𝔼 c, P c) = _
  linarith

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
