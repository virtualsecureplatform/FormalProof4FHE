import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareBits

/-! # The four marked products cannot all be accurate -/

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

variable {k : ℕ}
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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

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

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

local notation "Arm" => (SideKey) × (Packet)
local notation "Witness" => (SubKey) × (Err)
variable {i : {j : Edge k // live k l j}}

variable (h : LayoutFit k l (publicSamples k)) (L : Layout k i)

def fails (F : TrialRow) (u : Err) (X Y : Arm) :=
  ¬ Roll.accurate k h i.val (key L X Y) (F (merge L u X Y))

theorem impossible (hk : 1 ≤ k) (X Y : Bool → Arm)
    (hx : ∀ a, (X a).1 none = a) (hy : ∀ b, (Y b).1 none = b) (z : Equation k)
    (ha : ∀ a b, Roll.accurate k h i.val (key L (X a) (Y b)) z) : False := by
  let P := fun a b ↦ phase k (liftBits k h (key L (X a) (Y b))) z
  have hu (a b) : (mag (P a b - (D:T) * ((if a then 1 else 0) * (if b then 1 else 0)))).natAbs ≤
      tolerance k := by
    have ht := ha a b
    rw [Roll.accurate,Slope.target k hk,product h L,hx,hy] at ht
    exact ht
  have h₀ := hu false false
  have h₁ := hu false true
  have h₂ := hu true false
  have h₃ := hu true true
  simp only [Bool.false_eq_true,↓reduceIte,mul_zero,sub_zero,mul_one] at h₀ h₁ h₂ h₃
  have hh : P false false + P true true = P false true + P true false :=
    phase_sum h L _ _ _ _ _
  have he : (P false true - P false false) - (P true true - (D:T) - P true false) = (D:T) :=
    by linear_combination -hh
  have ht := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add h₁ h₀))
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add h₃ h₂)))
  rw [he,(Motion.scale_gap k hk).2] at ht
  have := (Motion.scale_gap k hk).1
  omega

theorem average_bool (f : Bool → ℝ) : (𝔼 a, f a) = (f false + f true)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num
  ring

theorem four (hk : 1 ≤ k) (F : TrialRow) (u : Err) (A B : SubRows)
    (x x' y y' : Witness) :
    1/4 ≤ 𝔼 a, 𝔼 b, flag (fails h L F u (arm A x x' a) (arm B y y' b)) := by
  let G := fun a b ↦ fails h L F u (arm A x x' a) (arm B y y' b)
  have he : ∃ a b, G a b := by
    by_contra! hn
    apply impossible h L hk (arm A x x') (arm B y y') (arm_bit _ _ _) (arm_bit _ _ _)
      (F (merge L u (arm A x x' false) (arm B y y' false)))
    intro a b
    exact Classical.byContradiction (hn a b)
  obtain ⟨a,b,hg⟩ := he
  change 1/4 ≤ 𝔼 a, 𝔼 b, flag (G a b)
  simp only [average_bool]
  have hn (a b) : 0 ≤ flag (G a b) := by unfold flag; split <;> norm_num
  have hv : flag (G a b) = 1 := by simp [flag,hg]
  cases a <;> cases b <;> linarith only [hv,hn true true,hn false true,hn true false,hn false false]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
