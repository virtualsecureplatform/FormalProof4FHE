import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTagSecurity

/-! # Transferring the second moment to a cleared helper bit -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

theorem clear_bound (o : Fin n) (G : Secret l → ℝ) (hn : ∀ s, 0 ≤ G s) :
    (𝔼 s, G (clear o s)) ≤ 2 * 𝔼 s, G s := by
  have hh := halve o (fun s ↦ if s o then 0 else G s) (by intro s hs; simp [hs])
  simp only [cleared,Bool.false_eq_true,↓reduceIte] at hh
  rw [← hh,two_mul]
  have ht : (𝔼 s, if s o then 0 else G s) ≤ 𝔼 s, G s := by
    apply Finset.expect_le_expect
    intro s _
    split
    · exact hn _
    exact le_rfl
  exact add_le_add ht ht

theorem linear (f : Batch l → Bool) (s : Secret l) (d : ℝ) (hd : 0 ≤ d) :
    2*d*(uniformRate f - (rate ρ s (fun Y ↦ f Y = true) + fee ρ l)) ≤
      d^2 + spread ρ f s := by
  have ht (u : Err) : 2*d*(uniformRate f - fixedRate (f ∘ shift u) s) ≤
      d^2 + (fixedRate (f ∘ shift u) s - uniformRate f)^2 := by
    linarith only [sq_nonneg (d + (fixedRate (f ∘ shift u) s - uniformRate f))]
  have hh := Span.mono_E wide ht
  rw [expectation_const_mul,SquaredBias.expectation_sub,expectation_const,expectation_add,
    expectation_const] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (noisy ρ f s) _) (by positivity)) hh

theorem switch (h : Room) (o : Fin n) {f : Batch l → Bool} {b : ℕ}
    (hf : Builds raw {f} b) {δ : ℝ}
    (hb : Bound l (addCost.eval k+b) δ) :
    uniformRate f ≤ (𝔼 s, rate ρ (clear o s) (fun Y ↦ f Y = true)) +
      (Real.sqrt (6*δ) + fee ρ l) := by
  let d := uniformRate f - ((𝔼 s, rate ρ (clear o s) (fun Y ↦ f Y = true)) + fee ρ l)
  suffices d ≤ Real.sqrt (6*δ) by unfold d at this; linarith
  by_cases hd : 0 ≤ d
  · have hs : ∀ s, 0 ≤ spread ρ f s := by
      intro s
      unfold spread expectation
      exact Finset.sum_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    have hu := (clear_bound o _ hs).trans
      (mul_le_mul_of_nonneg_left (spread_bound k ρ h hf hb) (by norm_num))
    have he := Finset.expect_le_expect (s := Finset.univ)
      (fun s _ ↦ linear ρ f (clear o s) d hd)
    simp only [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty] at he
    change 2*d*d ≤ d^2 + _ at he
    exact Real.le_sqrt_of_sq_le (by linarith only [he,hu])
  exact (le_of_not_ge hd).trans (Real.sqrt_nonneg _)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
