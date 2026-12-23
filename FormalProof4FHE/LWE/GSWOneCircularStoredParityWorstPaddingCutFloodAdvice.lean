import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodStep

/-! # Fixing the retry subset and fresh noise before sampling -/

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
namespace Mini.Remix.Roll.Wet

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


noncomputable def error (h : Room) (j : Edge k) (F : TrialRow) :=
  expectation draw (fun x ↦ flag (bad k h j F x.1 x.2))

theorem expanded (h : Room) (j : Edge k) (F : TrialRow) :
    error k h j F = 𝔼 s, expectation thin (conditional k h j F s) := by
  unfold conditional
  simp only [error,Pair.instanceDraw,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    exchange,observation]
  rw [Finset.expect_comm]

theorem select (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow) (p : ℝ) :
    ∃ (c : Tape) (u : Err), error k h j (replace k (shifted k f u) F c) ≤
      (1-p)*error k h j F + (𝔼 s, charge k ρ h j f p s) + price ρ l := by
  let G := fun (c : Tape) (u : Err) ↦ error k h j (replace k (shifted k f u) F c)
  obtain ⟨⟨c,u⟩,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun z : (Tape) × (Err) ↦ G z.1 z.2) Finset.univ_nonempty
  have hm : G c u ≤ 𝔼 d, expectation wide (G d) := by
    apply Finset.le_expect Finset.univ_nonempty
    intro d _
    rw [← expectation_const wide (G c u)]
    exact Span.mono_E wide (fun v ↦ hc (d,v) (Finset.mem_univ _))
  refine ⟨c,u,hm.trans ?_⟩
  have hs (s : Secret l) :
      expectation thin (fun e ↦ 𝔼 d, expectation wide
        (fun v ↦ conditional k h j (replace k (shifted k f v) F d) s e)) ≤
      expectation thin (fun e ↦ (1-p)*conditional k h j F s e + charge k ρ h j f p s + price ρ l) :=
    supported thin (one k ρ h j f F p s)
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ hs s)
  simp only [exchange,expectation_add,expectation_const,expectation_const_mul,
    Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty] at ht
  simp only [G,expanded,exchange]
  rw [Finset.expect_comm]
  refine le_trans (le_of_eq ?_) ht
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro d _
  exact swap wide thin (fun v e ↦ conditional k h j (replace k (shifted k f v) F d) s e)

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
