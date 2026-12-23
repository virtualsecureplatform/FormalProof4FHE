import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanMoment

/-! # Average narrow acceptance under an independent interval shift -/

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
namespace Mini.Remix.Roll.Wet.Public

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


open Tangent (gate)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
local notation "doubleBatch" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension l
local notation "halves" => splitEquiv R n (count l) (count l)


theorem uniform_shift (f : Batch l → Bool) (u : Err) :
    uniformRate (f ∘ shift u) = uniformRate f := by
  let e : Batch l ≃ Batch l := Equiv.addRight (0,u)
  simp only [uniformRate,Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Fintype.expect_equiv e
  intro x
  rcases x with ⟨x,y⟩
  simp [testBit,e,shift,Prod.mk_add_mk]

theorem expand_rate (f : Batch l → Bool) (s : Secret l) :
    fixedRate f s = 𝔼 A, expectation thin (fun e ↦ flag (f (observation s A e) = true)) := by
  have ht (X : Batch l) : Pr[= true | testBit f X].toReal = flag (f X = true) := by
    cases hx : f X <;> simp [testBit,flag,hx]
  simp only [fixedRate,Extrapolate.score,PartialSearch.event,ht,Tangent.Twin.fixed,Span.bind_E,
    expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    observation]

theorem smooth (s : Secret l) (A : Pad l) (e : Err) (he : e ∈ support thin)
    (P : Batch l → Prop) :
    expectation wide (fun u ↦ flag (P (shift u (observation s A e)))) ≤
    expectation wide (fun u ↦ flag (P (observation s A u))) + fee ρ l := by
  let K := fun y : Err ↦ (pure (decide (P (A,y))) : ProbComp Bool)
  have hb (i : Fin (count l)) := narrow_support_bound l _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)
  have hc : 1 ≤ count l := by unfold count errorCount publicSamples; omega
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Correction.Affine.Lossy.flood (ρ.bound l) (retries l) _
      (binaryEmbed s ᵥ* A) _ (fun i ↦ (hb i).trans (Nat.le_mul_of_pos_left _ hc)) K)
  have hk (y : Err) : Pr[= true | K y].toReal = flag (P (A,y)) := by
    by_cases hy : P (A,y) <;> simp [K,hy,flag]
  rw [PartialSearch.event,PartialSearch.event] at h
  simp only [hk] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

theorem noisy (f : Batch l → Bool) (s : Secret l) :
    expectation wide (fun u ↦ fixedRate (f ∘ shift u) s) ≤ rate ρ s (fun X ↦ f X = true) + fee ρ l := by
  simp only [expand_rate,Function.comp_apply,exchange,rate]
  rw [← Finset.expect_const (ι := Pad l) Finset.univ_nonempty (fee ρ l),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [swap]
  conv_rhs => rw [← expectation_const thin (_ + _)]
  exact supported thin (fun e he ↦ smooth ρ s A e he (fun X ↦ f X = true))

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
