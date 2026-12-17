import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeRepeat

/-! # Reusing one list of starts across all dyadic progressions -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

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


theorem coordinate {b : ℕ} (i : Fin b) (F : T → ℝ) :
    (𝔼 X : Fin b → T, F (X i)) = 𝔼 a, F a := by
  have he (a : T) : (𝔼 X : Fin b → T, F (X i)) = 𝔼 X : Fin b → T, F (X i+a) := by
    symm
    exact Fintype.expect_equiv (Equiv.addRight (fun _ : Fin b ↦ a)) _ _ (fun _ ↦ rfl)
  have hv (X : Fin b → T) : (𝔼 a, F (X i+a)) = 𝔼 a, F a :=
    Fintype.expect_equiv (Equiv.addLeft (X i)) _ _ (fun _ ↦ rfl)
  have hu := Finset.expect_congr (s := Finset.univ) rfl (fun a _ ↦ he a)
  conv_rhs at hu => rw [Finset.expect_comm]
  simpa only [hv,Finset.expect_const Finset.univ_nonempty] using hu

def missing (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T) :=
  ∃ t : Fin w, ∀ i, ¬hit k t.val m P (X i)

def wrongPoint (m q : ℕ) (Q : T → Prop) (X : Fin (m*q) → T) :=
  ∃ t : Fin w, ∃ u : Fin m, ∃ i, Q (point k t.val (X i) u.val)

theorem miss_bound (m q : ℕ) (P : T → Prop) (hp : 2 ≤ (m:ℝ)*(𝔼 a, flag (P a))) :
    (𝔼 X, flag (missing k m q P X)) ≤ ((w:ℕ):ℝ)*(1/2:ℝ)^q := by
  simpa only [missing,Fintype.card_fin] using!
    union_bound (fun (t : Fin w) (X : Fin (m*q) → T) ↦ ∀ i, ¬hit k t.val m P (X i))
      (fun t ↦ repeated k P t m q hp)

theorem error_bound (m q : ℕ) (Q : T → Prop) :
    (𝔼 X, flag (wrongPoint k m q Q X)) ≤
      ((w:ℕ):ℝ)*((m:ℝ)*(((m*q:ℕ):ℝ)*(𝔼 a, flag (Q a)))) := by
  have he (t : Fin w) (u : Fin m) (i : Fin (m*q)) :
      (𝔼 X : Fin (m*q) → T, flag (Q (point k t.val (X i) u.val))) ≤ 𝔼 a, flag (Q a) :=
    ((coordinate k i (fun a ↦ flag (Q (point k t.val a u.val)))).trans
      (shifted k Q _ _)).le
  simpa only [wrongPoint,Fintype.card_fin] using!
    union_bound (fun (t : Fin w) (X : Fin (m*q) → T) ↦
      ∃ u : Fin m, ∃ i, Q (point k t.val (X i) u.val)) (fun t ↦
        union_bound (fun (u : Fin m) (X : Fin (m*q) → T) ↦
          ∃ i, Q (point k t.val (X i) u.val)) (fun u ↦
            union_bound (fun i (X : Fin (m*q) → T) ↦ Q (point k t.val (X i) u.val)) (he t u)))

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
