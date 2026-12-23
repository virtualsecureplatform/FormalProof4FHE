import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodEvents

/-! # One retry conditional on the secret and original errors -/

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


noncomputable def conditional (h : Room) (j : Edge k) (F : TrialRow) (s : Secret l) (e : Err) :=
  𝔼 A, flag (bad k h j F s (observation s A e))

noncomputable def price (l : ℕ) := mixPrice l + fee ρ l

theorem one (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow)
    (p : ℝ) (s : Secret l) (e : Err) (he : e ∈ support thin) :
    (𝔼 c, expectation wide (fun u ↦ conditional k h j (replace k (shifted k f u) F c) s e)) ≤
    (1-p)*conditional k h j F s e + charge k ρ h j f p s + price ρ l := by
  let P := fun A ↦ loss k h j f s (bad k h j F s (observation s A e))
  have hh := average_hash ρ (l := l) (fun A B u ↦ P A (observation s B u))
  have hi := Finset.expect_le_expect (s := Finset.univ) (fun A _ ↦
    independent k ρ h j f p s (bad k h j F s (observation s A e)))
  have hv := Finset.expect_le_expect (s := Finset.univ) (fun A _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun c _ ↦ absorb ρ s (mixed A c) e he c (P A)))
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hv
  simp only [rate,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty] at hi
  simp only [conditional,exchange,actual]
  rw [Finset.expect_comm]
  refine hv.trans ((add_le_add_left (hh.trans (add_le_add_left hi _)) _).trans ?_)
  rw [price,add_assoc]

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
