import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateLimit

/-! # Varying one coefficient of a uniformly random quadratic form -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Form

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


open Gates
local notation "Active" => {j : Edge k // live k l j}
local notation "Weights" => {j : Edge k // live k l j} → T
local notation "Trials" => ({j : Edge k // live k l j} → T) → Trial k l

theorem active (h : Room) : Nonempty (Active) := by
  have hn : 2 ≤ n := by
    rw [dim_formula]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hc := h.cols
  exact ⟨⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by exact Nat.zero_lt_one⟩,hn⟩⟩

noncomputable def eval (h : Room) (s : Secret l) (B : Weights) :=
  ∑ i, B i * bit k (liftBits k h s) i.val

noncomputable def line (i : Active) (B : Weights) (a : T) :=
  B + Pi.single i a

theorem change_one (h : Room) (s : Secret l) (i : Active) (B : Weights) (a : T) :
    eval k h s (line k i B a) =
      eval k h s B + a*bit k (liftBits k h s) i.val := by
  simp [eval,line,add_mul,Pi.single_apply,ite_mul,Finset.sum_add_distrib]

theorem average_line (i : Active) (F : (Weights) → ℝ) :
    (𝔼 B, 𝔼 a, F (line k i B a)) = 𝔼 B, F B := by
  have he (a : T) : (𝔼 B, F (line k i B a)) = 𝔼 B, F B :=
    Fintype.expect_equiv (Equiv.addRight (Pi.single i a)) _ _ (fun _ ↦ rfl)
  rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

noncomputable def frequency (F : Trials) :=
  𝔼 Y, 𝔼 B, flag ((F B).accept Y = true)

theorem frequency_eq (i : Active) (F : Trials) :
    (𝔼 B, Gates.mean k (F ∘ line k i B)) = frequency k F := by
  unfold Gates.mean frequency
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun Y _ ↦ average_line k i (fun B ↦ flag ((F B).accept Y = true)))

end Mini.Remix.Roll.Wet.Public.Slope.Form

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
