import FormalProof4FHE.LWE.GSWOneCircularStoredShuffleChange

/-! # Real and zero stored scores in an exact Walsh identity -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredShuffle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open FirstMask (draw)
open SampleMix (fixed)
open FirstParity (given)

/-! ## The real and zero scores at each fixed binary word -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Tr" => HelperEntropy.Observation k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "via" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "gwt" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)
local notation "gshape" => shape (native k) (dimension k) (publicSamples k)
local notation "Tag" => Bits (dimension k) → Fin (count k) → ZMod (modulus k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "blank" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) χ

def prepared (F : offer) : Test := mix gshape gwt χ (via F)

def baseline (F : offer) : Test := mix gshape 0 χ (via F)

theorem compare (F : offer) (s : Ks) (Z : Tag) :
    score (given χ Z s) (via F) = IntervalDepth.observe k χ F s (Z s) := by
  have hz (X : Tr) (u : Fin M → R) : X + (0,u) = (X.1,X.2+u) := Prod.ext (add_zero _) rfl
  simp only [score,given,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    PackedOrdinary.shift,IntervalDepth.observe,NativePublic.run,hz]

theorem actual (F : offer) (s : Ks) :
    score (given (pure 0) (sig) s) (prepared k χ F) = score honest F := by
  rw [prepared,show (sig) = tag gshape gwt from rfl,shuffled,IntervalDepth.real_law]
  exact Finset.expect_congr rfl fun t _ ↦
    (compare k χ F t (sig)).trans (IntervalDepth.real_signal k χ F t).symm

theorem absent (F : offer) (s : Ks) :
    score (given (pure 0) (0 : Tag) s) (baseline k χ F) = score blank F := by
  have hz : tag gshape (0 : Fin M → R) = (0 : Tag) := by
    funext s c
    simp [tag,GSWBinaryRandomization.signal]
  rw [baseline,← hz,shuffled,hz,IntervalDepth.zero_law]
  refine Finset.expect_congr rfl fun t _ ↦ (compare k χ F t _).trans ?_
  rfl

theorem same (F : offer) :
    score ($ᵗ Tr) (prepared k χ F) = score ($ᵗ Tr) (baseline k χ F) := by
  rw [prepared,baseline,ideal_mix,ideal_mix]

end

/-! ## An exact Walsh identity for the original stored game -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "As" => Restriction.Masks (modulus k) (dimension k) (count k)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Tr" => HelperEntropy.Observation k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "Tag" => Bits (dimension k) → Fin (count k) → ZMod (modulus k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "blank" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) χ
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k) χ

def joint (s : Ks) (A : As) : Tr × Tr :=
  (draw s (sig s) A,draw s 0 A)

noncomputable def diff (F : offer) := score honest F - score blank F

noncomputable def matrix (F : offer) : Matrix (Tr × Tr) Ks ℝ :=
  Matrix.of fun Y x ↦ 2*(W:ℝ) *
    (yes (TableParity.test (baseline k χ F) x Y.2) - yes (TableParity.test (prepared k χ F) x Y.1))

theorem advantage (F : offer) : adv F = |diff k χ F| := rfl

theorem wave (Z : Tag) (s x : Ks) (D : Test) :
    (𝔼 A, yes (TableParity.test D x (draw s (Z s) A))) =
      1/2 - (Parity.walsh s x : ℝ) *
        ((score (given (pure 0) Z s) D - score ($ᵗ Tr) D)/(2*W)) := by
  have h := TableParity.centred (pure 0) Z s x D
  rw [exact_mask,← DigitSlice.wave] at h
  exact h

theorem identity (F : offer) (s x : Ks) :
    (𝔼 A, matrix k χ F (joint k s A) x) = (Parity.walsh s x : ℝ) * diff k χ F := by
  have hw : (W:ℝ) ≠ 0 := by unfold width scale; positivity
  simp only [matrix,Matrix.of_apply,joint,← Finset.mul_expect,Finset.expect_sub_distrib]
  have h := wave k 0 s x (baseline k χ F)
  rw [Pi.zero_apply] at h
  rw [h,wave k (sig),actual,absent,same,diff]
  field_simp
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredShuffle
