import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRoundWindow

/-! # Random mask shifts for a single rounded coordinate -/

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
namespace Mini.Remix.Roll.Wet.Public.Rounded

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


local notation "r" => radius l
local notation "B" => (radius l * radius l)
local notation "U" => ZMod (radius l * radius l)
attribute [local instance] base


theorem column (hl : 1 ≤ l) (s : Secret l) (j : Fin (count l)) :
    (𝔼 A : Pad l, flag (boundary ((binaryEmbed s ᵥ* A) j))) ≤ 3*(1/2:ℝ)^l := by
  by_cases hs : ∃ i, s i = true
  · obtain ⟨i,hi⟩ := hs
    let H := fun u : U ↦ Matrix.of (fun a : Fin n ↦ fun _ : Fin (count l) ↦
      Pi.single i (u.val:R) a)
    let F := fun A : Pad l ↦ flag (boundary ((binaryEmbed s ᵥ* A) j))
    have ht (u : U) : (𝔼 A, F A) = 𝔼 A, F (A+H u) := by
      symm
      exact Fintype.expect_equiv (Equiv.addRight (H u)) _ F (fun _ ↦ rfl)
    have he : (𝔼 A, F A) = 𝔼 A, 𝔼 u, F (A+H u) := by
      rw [Finset.expect_comm]
      simpa only [Finset.expect_const Finset.univ_nonempty] using
        Finset.expect_congr (s := Finset.univ) rfl (fun u _ ↦ ht u)
    change (𝔼 A, F A) ≤ _
    rw [he]
    apply Finset.expect_le Finset.univ_nonempty
    intro A _
    refine le_trans ?_ (window (low hl ((binaryEmbed s ᵥ* A) j + (r:R))))
    apply Finset.expect_le_expect
    intro u _
    have hh : (binaryEmbed s ᵥ* H u) j = (u.val:R) := by
      change (binaryEmbed s) ⬝ᵥ (Pi.single i (u.val:R)) = _
      rw [dotProduct_single]
      simp [binaryEmbed,hi]
    unfold F
    rw [vecMul_add,Pi.add_apply,hh]
    by_cases hb : boundary ((binaryEmbed s ᵥ* A) j + (u.val:R))
    · have hz := close_zero hl _ hb
      rw [add_right_comm,map_add,map_natCast,ZMod.natCast_zmod_val] at hz
      simp only [flag,ite_eq_left hb,ite_eq_left hz,le_refl]
    simp only [flag,ite_eq_right hb]
    split <;> norm_num
  push Not at hs
  have hz : (binaryEmbed s : Fin n → R) = 0 := by
    funext i
    simp [binaryEmbed,hs i]
  simp [hz,zero_safe hl,flag]

end Mini.Remix.Roll.Wet.Public.Rounded

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
