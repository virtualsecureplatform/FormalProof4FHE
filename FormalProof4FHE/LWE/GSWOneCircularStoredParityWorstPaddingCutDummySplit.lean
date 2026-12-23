import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDummySecret

/-! # One linear check for complementary masks -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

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
open Rounded.Adaptive (left right)

def complementary (h : Room) (o : Fin n) (F : Plans) :=
  ∀ (A : Pad l) (b c : Err) (x : Vec),
    (F x).accept (pair o A b c) = true → (F x).accept (pair o A c b) = true →
    ∀ i, i ≠ o → part k h ((F x).answer (pair o A b c)) i +
      part k h ((F x).answer (pair o A c b)) i = -x i

def miss (h : Room) (o : Fin n) (F : Plans) (s : Secret l) (Y : Batch l) (x : Vec) :=
  joint k o (F x) Y = true ∧
    ¬ (mag (((F x).answer Y).2 - dotProduct (binaryEmbed s)
      (part k h ((F x).answer Y)))).natAbs ≤ rootFactor k

theorem single_check (h : Room) (o : Fin n) (F : Plans) (hc : complementary k h o F)
    (s : Secret l) (hs : s o = false) (A : Pad l) (b c : Err) (x : Vec) :
    wrong k h o F s (pair o A b c) x = miss k h o F s (pair o A b c) x := by
  simp only [wrong,miss,hs,true_and,joint,reverse,Bool.and_eq_true]
  let v := part k h ((F x).answer (pair o A b c))
  let u := part k h ((F x).answer (pair o A c b))
  let z := ((F x).answer (pair o A b c)).2
  apply propext
  refine ⟨fun ⟨ha,hb⟩ ↦ ⟨ha,?_⟩,fun ⟨ha,hb⟩ ↦ ⟨ha,Or.inl hb⟩⟩
  have he : dotProduct (binaryEmbed s) (u + x) = -dotProduct (binaryEmbed s) v := by
    rw [dotProduct,dotProduct,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = o
    · simp [hi,binaryEmbed,hs]
    have hu : v i + u i = -x i := hc A b c x ha.1 ha.2 i hi
    rw [Pi.add_apply,show u i + x i = -v i from by linear_combination hu,mul_neg]
  rcases hb with ht|ht
  · exact ht
  rw [he,show -z - -dotProduct (binaryEmbed s) v =
    -(z - dotProduct (binaryEmbed s) v) by abel,LatticeCrypto.centeredRepr_natAbs_neg] at ht
  exact ht

theorem risk_eq (ρ : Flood) (h : Room) (o : Fin n) (F : Plans)
    (hc : complementary k h o F) :
    risk k ρ h o F + risk k ρ h o F =
      test ρ o (fun s Y ↦ 𝔼 x, flag (miss k h o F s Y x)) := by
  rw [double]
  simp only [test,single_check k h o F hc _ (cleared o _)]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
